use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Seek, SeekFrom, Write};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, PoisonError};

use llvtp_ir::{ClosedTerm, IrError, Library, Limits, Meta, encode_within};
use llvtp_lean4_checker::Program;
use llvtp_theory::Manifest;
use llvtp4lean::{EmitError, Emitter, ImportError, TempDir};

use crate::backend::Backend;
use crate::check::{Backends, CheckOptions, Report, check};
use crate::source::{Files, Input, LoadError, LoadOptions, Modules, source_emitter};
use crate::terms::load_program;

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

    /// Returns to an earlier length.
    fn truncate(&mut self, len: u64) {
        self.len = len;
        // If this fails, the remains only take up space.
        let _ = self.file.set_len(len);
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
    /// The modules in the form that questions about terms need.
    program: Mutex<Option<Arc<Program>>>,
}

#[derive(Debug)]
#[non_exhaustive]
pub enum EnvError {
    /// The environment holds no module.
    NothingLoaded,
    Load(LoadError),
    Emit(EmitError),
    Source(llvtp_source::EmitError),
}

impl fmt::Display for EnvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NothingLoaded => write!(f, "the environment holds no module"),
            Self::Load(error) => write!(f, "{error}"),
            Self::Emit(error) => write!(f, "{error}"),
            Self::Source(error) => write!(f, "{error}"),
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
        Self {
            manifest,
            options,
            library: Library::new(),
            meta: None,
            store: None,
            program: Mutex::default(),
        }
    }

    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    pub(crate) fn options(&self) -> &LoadOptions {
        &self.options
    }

    /// Metadata of the first module.
    pub(crate) fn meta(&self) -> Option<&Meta> {
        self.meta.as_ref()
    }

    /// All declarations loaded so far.
    pub fn library(&self) -> &Library {
        &self.library
    }

    /// Reads containers and links their modules to those already loaded. On
    /// failure the environment is as before.
    pub fn load_containers(&mut self, input: impl BufRead) -> Result<(), EnvError> {
        let mut input = Input::containers(&self.options, input);
        self.load(&mut input, false)
    }

    /// Also requires every module to belong to this environment's theory
    /// and to have a known revision. A mismatch rolls back the entire input.
    pub fn load_containers_for_theory(&mut self, input: impl BufRead) -> Result<(), EnvError> {
        let mut input = Input::containers(&self.options, input);
        self.load(&mut input, true)
    }

    /// Like [`load_containers`](Self::load_containers) for a Lean 4 export.
    /// What has already been loaded is compared rather than loaded again.
    pub fn load_lean_export(&mut self, input: impl BufRead) -> Result<(), EnvError> {
        let manifest = self.manifest.clone();
        let mut input = Input::lean_export(&manifest, &self.options, input);
        self.load(&mut input, true)
    }

    /// Like [`load_containers`](Self::load_containers) for an export of a prover that
    /// reads source, depending on the theory.
    pub fn load_prover_export(&mut self, input: impl BufRead) -> Result<(), EnvError> {
        let manifest = self.manifest.clone();
        let mut input = Input::prover_export(&manifest, &self.options, input);
        self.load(&mut input, true)
    }

    /// Reads a term written like a Lean 4 export that has no declarations.
    pub fn read_term(&self, input: impl BufRead) -> Result<ClosedTerm, ImportError> {
        llvtp4lean::read_term(&self.manifest, &self.options.limits, input)
    }

    /// Loads files of either kind, in the order given.
    pub fn load_files(
        &mut self,
        paths: impl IntoIterator<Item = impl Into<PathBuf>>,
    ) -> Result<(), EnvError> {
        let manifest = self.manifest.clone();
        let mut files = Files::new(&manifest, self.options.clone(), paths);
        self.load(&mut files, false)
    }

    fn load(&mut self, modules: &mut dyn Modules, require_theory: bool) -> Result<(), EnvError> {
        self.forget_program();
        let mut store = match self.store.take() {
            Some(store) => store,
            None => Store::new()?,
        };
        let (len, mark) = (store.len, self.library.mark());
        let limits = &self.options.limits;
        let mut meta = self.meta.clone();
        let mut read = || -> Result<(), LoadError> {
            while let Some(loaded) = modules.next_module(&mut self.library)? {
                if require_theory {
                    loaded.require_theory(&self.manifest)?;
                }
                let module = loaded.module;
                // An export with nothing new gives an empty module.
                if meta.is_none() || !module.decls().is_empty() {
                    // What is stored has to be readable again.
                    store.append(&encode_within(&module, &self.library, limits)?)?;
                }
                meta.get_or_insert_with(|| module.meta().clone());
            }
            Ok(())
        };
        let result = read();
        match result {
            Ok(()) => self.meta = meta,
            Err(_) => {
                store.truncate(len);
                self.library.rollback(mark);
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

    /// All modules, ready for questions about terms.
    pub(crate) fn program(&self) -> Result<Arc<Program>, EnvError> {
        let mut program = self.program.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(program) = &*program {
            return Ok(Arc::clone(program));
        }
        let mut modules = self.modules()?;
        let loaded = load_program(&mut modules, &self.options.limits, self.library.memory())?;
        Ok(Arc::clone(program.insert(Arc::new(loaded))))
    }

    fn forget_program(&self) {
        *self.program.lock().unwrap_or_else(PoisonError::into_inner) = None;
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

    /// Writes a single Rocq or Agda source file from the stored modules.
    pub fn write_prover_source(&self, out: &mut impl Write) -> Result<(), EnvError> {
        write_prover_source(&self.manifest, &self.options.limits, &mut self.modules()?, out)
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
        // The check needs the memory.
        self.forget_program();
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

/// Writes one source library using the same emitter as the delegated checker.
pub fn write_prover_source(
    manifest: &Manifest,
    limits: &Limits,
    modules: &mut dyn Modules,
    out: &mut impl Write,
) -> Result<(), EnvError> {
    let mut emitter = source_emitter(&manifest.theory).ok_or_else(|| {
        EnvError::Source(llvtp_source::EmitError::Unsupported(format!(
            "{} has no source emitter",
            manifest.theory
        )))
    })?;
    let mut library = Library::new();
    while let Some(loaded) = modules.next_module(&mut library)? {
        loaded.require_theory(manifest)?;
        emitter.module(&loaded.module, &loaded.digests).map_err(EnvError::Source)?;
        let used = library.memory() + modules.memory() + emitter.memory() + loaded.module.memory();
        if used > limits.memory {
            return Err(
                LoadError::Ir(IrError::Limit { what: "memory", limit: limits.memory }).into()
            );
        }
    }
    out.write_all(emitter.finish().map_err(EnvError::Source)?.text.as_bytes())?;
    Ok(())
}
