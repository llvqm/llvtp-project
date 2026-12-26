use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read};
use std::path::{Path, PathBuf};

use llvtp_ir::{Containers, IrError, Library, Limits, LinkedId, Module, ModuleDigests, ReadError};
use llvtp_source::EmitSource;
use llvtp_theory::{Manifest, agda, rocq};
use llvtp4lean::{ImportError, Imported, Importer};

#[derive(Debug)]
#[non_exhaustive]
pub enum LoadError {
    Io(io::Error),
    Ir(IrError),
    Import(ImportError),
    ImportSource(llvtp_source::ImportError),
    /// There is no module at all.
    Nothing,
    /// The modules are too large for LLVTP's own checker.
    TooLarge(String),
    InFile {
        path: PathBuf,
        error: Box<LoadError>,
    },
}

impl LoadError {
    /// The error without the name of the file.
    pub fn cause(&self) -> &Self {
        match self {
            Self::InFile { error, .. } => error.cause(),
            error => error,
        }
    }
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "{error}"),
            Self::Ir(error) => write!(f, "{error}"),
            Self::Import(error) => write!(f, "{error}"),
            Self::ImportSource(error) => write!(f, "{error}"),
            Self::Nothing => write!(f, "there is no module"),
            Self::TooLarge(what) => write!(f, "{what}"),
            Self::InFile { path, error } => write!(f, "{}: {error}", path.display()),
        }
    }
}

impl std::error::Error for LoadError {}

impl From<io::Error> for LoadError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl From<IrError> for LoadError {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

impl From<ReadError> for LoadError {
    fn from(error: ReadError) -> Self {
        match error {
            ReadError::Io(error) => Self::Io(error),
            ReadError::Ir(error) => Self::Ir(error),
        }
    }
}

/// A module that has been linked to those before it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loaded {
    pub module: Module,
    pub digests: ModuleDigests,
    /// Number of the module's first declaration in the library.
    pub first: LinkedId,
}

impl Loaded {
    /// For operations that translate a module using a particular profile.
    /// Structural inspection and the audit can also read foreign modules.
    pub fn require_theory(&self, manifest: &Manifest) -> Result<(), LoadError> {
        let meta = self.module.meta();
        if meta.theory != manifest.theory {
            return Err(IrError::MixedTheories {
                expected: manifest.theory.clone(),
                found: meta.theory.clone(),
            }
            .into());
        }
        if manifest.revision(meta.theory_revision).is_none() {
            return Err(IrError::UnsupportedVersion {
                what: "theory revision",
                found: meta.theory_revision.to_string(),
            }
            .into());
        }
        Ok(())
    }
}

/// Modules in the order in which they are linked, one at a time.
pub trait Modules {
    /// Reads the next module and links it to `library`, which must be the same
    /// each time. Returns `None` after the last one.
    fn next_module(&mut self, library: &mut Library) -> Result<Option<Loaded>, LoadError>;

    /// Approximate memory held between modules, in bytes.
    fn memory(&self) -> u64;
}

/// How to read modules.
#[derive(Debug, Clone)]
pub struct LoadOptions {
    pub limits: Limits,
    /// When an export is read, a module ends at this many terms.
    pub module_terms: usize,
}

impl Default for LoadOptions {
    fn default() -> Self {
        Self { limits: Limits::default(), module_terms: llvtp4lean::MODULE_TERMS }
    }
}

enum Format<'a, R> {
    Containers(Containers<R>),
    Export(Box<Importer<'a, R>>),
    /// An export that is one module, from a prover that reads source. Nothing is left
    /// once it was read.
    Whole(&'a Manifest, Option<R>),
}

/// The modules in one input.
pub struct Input<'a, R> {
    limits: Limits,
    format: Format<'a, R>,
    empty: bool,
}

impl<'a, R: BufRead> Input<'a, R> {
    pub fn containers(options: &LoadOptions, input: R) -> Self {
        let limits = options.limits.clone();
        let format = Format::Containers(Containers::new(input, limits.clone()));
        Self { limits, format, empty: true }
    }

    pub fn lean_export(manifest: &'a Manifest, options: &LoadOptions, input: R) -> Self {
        let limits = options.limits.clone();
        let importer = Importer::new(manifest, limits.clone(), options.module_terms, input);
        Self { limits, format: Format::Export(Box::new(importer)), empty: true }
    }

    /// An export of a prover that reads source, depending on the theory.
    pub fn prover_export(manifest: &'a Manifest, options: &LoadOptions, input: R) -> Self {
        let format = Format::Whole(manifest, Some(input));
        Self { limits: options.limits.clone(), format, empty: true }
    }

    /// Tells containers and exports apart by the first byte. What an export is like
    /// depends on the theory.
    pub fn detect(
        manifest: &'a Manifest,
        options: &LoadOptions,
        mut input: R,
    ) -> Result<Self, LoadError> {
        let is_export = input.fill_buf()?.first() == Some(&b'{');
        Ok(match (is_export, manifest.theory.as_str()) {
            (false, _) => Self::containers(options, input),
            (true, rocq::THEORY | agda::THEORY) => Self::prover_export(manifest, options, input),
            (true, _) => Self::lean_export(manifest, options, input),
        })
    }
}

/// What writes source for the prover of a theory, if it reads source.
pub fn source_emitter(theory: &str) -> Option<Box<dyn EmitSource>> {
    match theory {
        rocq::THEORY => Some(Box::new(llvtp4rocq::Emitter::new())),
        agda::THEORY => Some(Box::new(llvtp4agda::Emitter::new())),
        _ => None,
    }
}

/// Reads an export of a prover that reads source.
pub(crate) fn import_whole(
    manifest: &Manifest,
    limits: &Limits,
    input: impl BufRead,
) -> Result<Module, llvtp_source::ImportError> {
    match manifest.theory.as_str() {
        rocq::THEORY => llvtp4rocq::import(manifest, limits, input),
        agda::THEORY => llvtp4agda::import(manifest, limits, input),
        theory => {
            let message = format!("exports of {theory} cannot be read as one module");
            Err(llvtp_source::ImportError { line: 0, kind: message.into() })
        }
    }
}

fn link(module: Module, library: &mut Library, limits: &Limits) -> Result<Loaded, LoadError> {
    let limit = limits.memory;
    if library.memory() + module.memory() > limit {
        return Err(IrError::Limit { what: "memory", limit }.into());
    }
    let digests = ModuleDigests::compute(&module, limits)?;
    let first = library.link(&module, &digests, limits)?;
    Ok(Loaded { module, digests, first })
}

impl<R: BufRead> Modules for Input<'_, R> {
    fn next_module(&mut self, library: &mut Library) -> Result<Option<Loaded>, LoadError> {
        let loaded = match &mut self.format {
            Format::Containers(containers) => match containers.read_next()? {
                Some(container) => Some(link(container.module, library, &self.limits)?),
                None => None,
            },
            Format::Whole(manifest, input) => match input.take() {
                Some(input) => {
                    let module = import_whole(manifest, &self.limits, input)
                        .map_err(LoadError::ImportSource)?;
                    Some(link(module, library, &self.limits)?)
                }
                None => None,
            },
            Format::Export(importer) => {
                let imported = importer.next_module(library).map_err(LoadError::Import)?;
                imported.map(|Imported { module, digests, first }| Loaded {
                    module,
                    digests,
                    first,
                })
            }
        };
        if loaded.is_none() && self.empty {
            return Err(LoadError::Nothing);
        }
        self.empty = false;
        Ok(loaded)
    }

    fn memory(&self) -> u64 {
        match &self.format {
            Format::Containers(_) | Format::Whole(..) => 0,
            Format::Export(importer) => importer.memory(),
        }
    }
}

/// The modules in some files, in the order given. `-` is standard input.
pub struct Files<'a> {
    manifest: &'a Manifest,
    options: LoadOptions,
    paths: std::vec::IntoIter<PathBuf>,
    current: Option<(PathBuf, Input<'a, Box<dyn BufRead>>)>,
}

impl<'a> Files<'a> {
    pub fn new(
        manifest: &'a Manifest,
        options: LoadOptions,
        paths: impl IntoIterator<Item = impl Into<PathBuf>>,
    ) -> Self {
        let paths: Vec<PathBuf> = paths.into_iter().map(Into::into).collect();
        Self { manifest, options, paths: paths.into_iter(), current: None }
    }
}

fn open<'a>(
    manifest: &'a Manifest,
    options: &LoadOptions,
    path: &Path,
) -> Result<Input<'a, Box<dyn BufRead>>, LoadError> {
    let input: Box<dyn Read> =
        if path == "-" { Box::new(io::stdin()) } else { Box::new(File::open(path)?) };
    let input: Box<dyn BufRead> = Box::new(BufReader::with_capacity(1 << 20, input));
    Input::detect(manifest, options, input)
}

impl Modules for Files<'_> {
    fn next_module(&mut self, library: &mut Library) -> Result<Option<Loaded>, LoadError> {
        loop {
            let (path, input) = match &mut self.current {
                Some(current) => current,
                none => {
                    let Some(path) = self.paths.next() else { return Ok(None) };
                    let input = open(self.manifest, &self.options, &path);
                    let input = input.map_err(|error| in_file(&path, error))?;
                    none.insert((path, input))
                }
            };
            match input.next_module(library).map_err(|error| in_file(path, error))? {
                Some(loaded) => return Ok(Some(loaded)),
                None => self.current = None,
            }
        }
    }

    fn memory(&self) -> u64 {
        self.current.as_ref().map_or(0, |(_, input)| input.memory())
    }
}

fn in_file(path: &Path, error: LoadError) -> LoadError {
    LoadError::InFile { path: path.to_owned(), error: Box::new(error) }
}
