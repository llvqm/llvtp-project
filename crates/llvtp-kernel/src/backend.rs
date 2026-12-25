use std::fs::File;
use std::io::{BufWriter, Write as _};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

use llvtp_ir::Module;
use llvtp4lean::EmitError;

use crate::process::TempDir;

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

/// One module to check.
#[derive(Debug)]
pub struct Job<'a> {
    module: &'a Module,
    axioms: &'a [String],
    timeout: Duration,
    lean_export: OnceLock<Result<(TempDir, PathBuf), String>>,
}

impl<'a> Job<'a> {
    /// `axioms` are those the checker should let pass. The audit has already
    /// decided that nothing depends on any other axiom.
    pub fn new(module: &'a Module, axioms: &'a [String], timeout: Duration) -> Self {
        Self { module, axioms, timeout, lean_export: OnceLock::new() }
    }

    pub fn module(&self) -> &Module {
        self.module
    }

    pub fn axioms(&self) -> &[String] {
        self.axioms
    }

    /// Time limit for each checker.
    pub fn timeout(&self) -> Duration {
        self.timeout
    }

    /// The module as a Lean export, in a temporary file that all checkers
    /// share and that lasts as long as the job.
    pub fn lean_export(&self) -> Result<&Path, String> {
        let write = || {
            let dir = TempDir::new()?;
            let path = dir.path().join("module.ndjson");
            let mut file = BufWriter::with_capacity(1 << 16, File::create_new(&path)?);
            llvtp4lean::emit(self.module, &mut file)?;
            file.flush()?;
            Ok::<_, EmitError>((dir, path))
        };
        let export = self.lean_export.get_or_init(|| write().map_err(|error| error.to_string()));
        match export {
            Ok((_, path)) => Ok(path),
            Err(error) => Err(format!("cannot write the export: {error}")),
        }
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

    /// Checks every declaration of the module. Implementations must return
    /// [`Verdict::Accepted`] only for an unmistakable success.
    fn check(&self, job: &Job<'_>) -> Verdict;
}
