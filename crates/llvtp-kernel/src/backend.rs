use std::fs::File;
use std::io::{self, BufWriter};
use std::path::{Path, PathBuf};
use std::time::Duration;

use llvtp_ir::{Limits, Module};
use llvtp_lean4_checker::Program;
use llvtp_source::Source;
use llvtp4lean::{EmitError, Emitter, TempDir};

/// What a checker can tell. Informational: LLVTP does not rely on any of it
/// for soundness.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Capabilities {
    /// The checker says how many constants it checked, so that skipped ones
    /// are noticed.
    pub reports_count: bool,
    /// The checker refuses axioms that are not permitted.
    pub enforces_axioms: bool,
    /// The checker tells a wrong proof from an internal failure.
    pub explains_rejection: bool,
}

/// The form in which a checker reads modules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// A file, see [`Job::lean_export`].
    LeanExport,
    /// In memory, see [`Job::program`].
    Program,
    /// Source with what has to come of it, see [`Job::source`].
    Source,
}

/// Lean's text form of the modules to check, in a temporary file that all
/// checkers share. It is written from what is stored, module by module.
#[derive(Debug)]
pub struct LeanExport {
    path: PathBuf,
    emitter: Emitter<BufWriter<File>>,
    _dir: TempDir,
}

impl LeanExport {
    pub fn create(limits: &Limits) -> io::Result<Self> {
        let dir = TempDir::new()?;
        let path = dir.path().join("modules.ndjson");
        let file = BufWriter::with_capacity(1 << 16, File::create_new(&path)?);
        Ok(Self { path, emitter: Emitter::new(file, limits), _dir: dir })
    }

    pub fn add(&mut self, module: &Module) -> Result<(), EmitError> {
        self.emitter.module(module)
    }

    /// Approximate memory in use, in bytes.
    pub fn memory(&self) -> u64 {
        self.emitter.memory()
    }

    /// Finishes the file and releases everything else.
    pub fn finish(self) -> Result<FinishedExport, EmitError> {
        self.emitter.finish()?;
        Ok(FinishedExport { path: self.path, _dir: self._dir })
    }
}

#[derive(Debug)]
pub struct FinishedExport {
    path: PathBuf,
    _dir: TempDir,
}

/// Modules to check, together with all that they import.
#[derive(Debug)]
pub struct Job<'a> {
    pub(crate) lean_export: Result<FinishedExport, String>,
    pub(crate) program: Result<Program, String>,
    pub(crate) source: Result<Source, String>,
    pub(crate) constant_count: usize,
    pub(crate) axioms: &'a [String],
    pub(crate) timeout: Duration,
    pub(crate) limits: Limits,
}

impl<'a> Job<'a> {
    /// `axioms` are those the checker should let pass. The audit has already
    /// decided that nothing depends on any other axiom.
    pub fn new(
        lean_export: FinishedExport,
        constant_count: usize,
        axioms: &'a [String],
        timeout: Duration,
    ) -> Self {
        let unused = || "no checker needs it".to_owned();
        Self {
            lean_export: Ok(lean_export),
            program: Err(unused()),
            source: Err(unused()),
            constant_count,
            axioms,
            timeout,
            limits: Limits::default(),
        }
    }

    /// A job for a prover that reads source.
    pub fn for_source(source: Source, axioms: &'a [String], timeout: Duration) -> Self {
        let unused = || "no checker needs it".to_owned();
        let constant_count = source.declarations.len();
        Self {
            lean_export: Err(unused()),
            program: Err(unused()),
            source: Ok(source),
            constant_count,
            axioms,
            timeout,
            limits: Limits::default(),
        }
    }

    /// Limits for reading and comparing the checker's output.
    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    /// Number of constants that all declarations introduce.
    pub fn constant_count(&self) -> usize {
        self.constant_count
    }

    pub fn axioms(&self) -> &[String] {
        self.axioms
    }

    /// Time limit for each checker.
    pub fn timeout(&self) -> Duration {
        self.timeout
    }

    /// The modules as one Lean export, which lasts as long as the job.
    pub fn lean_export(&self) -> Result<&Path, String> {
        match &self.lean_export {
            Ok(export) => Ok(&export.path),
            Err(error) => Err(format!("cannot write the export: {error}")),
        }
    }

    /// The modules as terms in memory.
    pub fn program(&self) -> Result<&Program, String> {
        self.program.as_ref().map_err(|error| format!("cannot load the modules: {error}"))
    }

    /// The modules as source for the prover of their theory.
    pub fn source(&self) -> Result<&Source, String> {
        self.source.as_ref().map_err(Clone::clone)
    }
}

/// What a checker said.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Accepted,
    Rejected(String),
    /// Neither: a timeout, a crash, or an answer that was not understood.
    Inconclusive(String),
}

/// A type checker for some theory.
pub trait Backend: Send + Sync {
    /// Stable name, as used in theory manifests.
    fn id(&self) -> &str;

    /// Version, as used in theory manifests.
    fn version(&self) -> &str;

    fn capabilities(&self) -> Capabilities;

    /// What the checker reads. A job has only the forms that some checker
    /// asks for.
    fn form(&self) -> Form {
        Form::LeanExport
    }

    /// Checks every declaration of the modules. Implementations must return
    /// [`Verdict::Accepted`] only for an unmistakable success.
    ///
    /// `revision` says which rules of the theory count. The manifest lists this
    /// checker for it. A checker that knows only one set of rules can ignore it.
    fn check(&self, job: &Job<'_>, revision: u32) -> Verdict;
}

impl<T: Backend + ?Sized> Backend for &T {
    fn id(&self) -> &str {
        (**self).id()
    }
    fn version(&self) -> &str {
        (**self).version()
    }
    fn capabilities(&self) -> Capabilities {
        (**self).capabilities()
    }
    fn form(&self) -> Form {
        (**self).form()
    }
    fn check(&self, job: &Job<'_>, revision: u32) -> Verdict {
        (**self).check(job, revision)
    }
}
