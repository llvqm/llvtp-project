use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Seek, SeekFrom, Write};
use std::path::PathBuf;

use llvtp_ir::{Library, Meta, encode};
use llvtp_theory::Manifest;
use llvtp4lean::{EmitError, Emitter, TempDir};

use crate::backend::Backend;
use crate::check::{Backends, CheckOptions, Report, check};
use crate::source::{Input, LoadError, LoadOptions, Loaded, Modules};

/// The containers of all loaded modules, one after another.
#[derive(Debug)]
struct Store {
    file: File,
    len: u64,
    path: PathBuf,
    _dir: TempDir,
}

impl Store {
    fn new() -> io::Result<Self> {
        let dir = TempDir::new()?;
        let path = dir.path().join("modules.llvtp");
        Ok(Self { file: File::create_new(&path)?, len: 0, path, _dir: dir })
    }

    /// Writes at the end of what counts, over any remains of a failure.
    fn append(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.file.seek(SeekFrom::Start(self.len))?;
        self.file.write_all(bytes)?;
        self.len += bytes.len() as u64;
        Ok(())
    }
}

/// A theory profile and modules that are linked to each other. The modules
/// are kept in a temporary file rather than in memory.
#[derive(Debug)]
pub struct Environment {
    manifest: Manifest,
    options: LoadOptions,
    library: Library,
    /// Metadata of the first module.
    meta: Option<Meta>,
    store: Option<Store>,
}

#[derive(Debug)]
#[non_exhaustive]
pub enum EnvError {
    /// The environment holds no module.
    NothingLoaded,
    Load(LoadError),
    Emit(EmitError),
}

impl fmt::Display for EnvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NothingLoaded => write!(f, "the environment holds no module"),
            Self::Load(error) => write!(f, "{error}"),
            Self::Emit(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for EnvError {}

impl From<LoadError> for EnvError {
    fn from(error: LoadError) -> Self {
        Self::Load(error)
    }
}

impl From<EmitError> for EnvError {
    fn from(error: EmitError) -> Self {
        Self::Emit(error)
    }
}

impl From<io::Error> for EnvError {
    fn from(error: io::Error) -> Self {
        Self::Load(LoadError::Io(error))
    }
}

impl Environment {
    pub fn new(manifest: Manifest, options: LoadOptions) -> Self {
        Self { manifest, options, library: Library::new(), meta: None, store: None }
    }

    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    /// All declarations loaded so far.
    pub fn library(&self) -> &Library {
        &self.library
    }

    /// Reads containers and links their modules to those already loaded. On
    /// failure the environment is as before.
    pub fn load_containers(&mut self, input: impl BufRead) -> Result<(), EnvError> {
        let mut input = Input::containers(&self.options, input);
        self.load(&mut input)
    }

    /// Like [`load_containers`](Self::load_containers) for a Lean 4 export.
    /// What has already been loaded is compared rather than loaded again.
    pub fn load_lean_export(&mut self, input: impl BufRead) -> Result<(), EnvError> {
        let manifest = self.manifest.clone();
        let mut input = Input::lean_export(&manifest, &self.options, input);
        self.load(&mut input)
    }

    fn load(&mut self, modules: &mut dyn Modules) -> Result<(), EnvError> {
        let mut store = match self.store.take() {
            Some(store) => store,
            None => Store::new()?,
        };
        let (len, linked) = (store.len, self.library.len());
        let mut meta = self.meta.clone();
        let mut read = || -> Result<(), LoadError> {
            while let Some(Loaded { module, .. }) = modules.next_module(&mut self.library)? {
                // An export with nothing new gives an empty module.
                if meta.is_none() || !module.decls().is_empty() {
                    store.append(&encode(&module))?;
                }
                meta.get_or_insert_with(|| module.meta().clone());
            }
            Ok(())
        };
        let result = read();
        match result {
            Ok(()) => self.meta = meta,
            Err(_) => {
                store.len = len;
                self.library.truncate(linked);
            }
        }
        self.store = Some(store);
        Ok(result?)
    }

    /// Reads the loaded modules again from the first.
    fn modules(&self) -> Result<Input<'static, impl BufRead + use<>>, EnvError> {
        let store = self.store.as_ref().filter(|_| self.meta.is_some());
        let store = store.ok_or(EnvError::NothingLoaded)?;
        let file = io::Read::take(File::open(&store.path)?, store.len);
        Ok(Input::containers(&self.options, BufReader::with_capacity(1 << 20, file)))
    }

    /// Writes the modules as containers.
    pub fn write_containers(&self, out: &mut impl Write) -> Result<(), EnvError> {
        let store = self.store.as_ref().filter(|_| self.meta.is_some());
        let store = store.ok_or(EnvError::NothingLoaded)?;
        io::copy(&mut io::Read::take(File::open(&store.path)?, store.len), out)?;
        Ok(())
    }

    /// Writes all modules as one Lean 4 export.
    pub fn write_lean_export(&self, out: &mut impl Write) -> Result<(), EnvError> {
        let mut library = Library::new();
        let mut modules = self.modules()?;
        let mut emitter = Emitter::new(out, &self.options.limits);
        while let Some(loaded) = modules.next_module(&mut library)? {
            emitter.module(&loaded.module)?;
        }
        emitter.finish()?;
        Ok(())
    }

    /// Checks all modules with the given checkers.
    pub fn check(
        &self,
        backends: &[&dyn Backend],
        options: &CheckOptions,
    ) -> Result<Report, EnvError> {
        self.check_with(
            |_| Ok(backends.iter().map(|&backend| Box::new(backend) as _).collect()),
            options,
        )
    }

    /// Like [`check`](Self::check), with checkers that depend on where the
    /// first module comes from.
    pub fn check_with<'b, E: From<EnvError> + From<LoadError>>(
        &self,
        backends: impl FnOnce(&Meta) -> Result<Backends<'b>, E>,
        options: &CheckOptions,
    ) -> Result<Report, E> {
        let mut modules = self.modules()?;
        check(&self.manifest, &self.options.limits, &mut modules, backends, options)
    }

    /// See [`crate::Certificate::validate`].
    pub fn validate(
        &self,
        certificate: &crate::Certificate,
    ) -> Result<Result<(), crate::CertError>, EnvError> {
        Ok(certificate.validate(&self.manifest, &mut self.modules()?)?)
    }
}
