pub(crate) mod agda;
pub(crate) mod leanchecker;
pub(crate) mod nanoda;
pub(crate) mod native;
pub(crate) mod rocq;

use std::collections::BTreeSet;
use std::fmt;
use std::io::BufRead;
use std::path::{Path, PathBuf};

use llvtp_ir::{Limits, ModuleDigests};
use llvtp_source::Source;
use llvtp_theory::Manifest;

use crate::backend::{Backend, Capabilities};
use crate::check::Backends;
use crate::source::import_whole;
use crate::toolchain::{Choice, Toolchain, ToolchainError};
use agda::Agda;
use leanchecker::LeanChecker;
use nanoda::Nanoda;
use native::Native;
use rocq::Rocq;

/// Names of all checkers for Lean. The first one is the default.
pub const BACKENDS: [&str; 3] = ["leanchecker", "llvtp", "nanoda"];

/// Names of all checkers for a theory. The first one is the default.
pub fn checkers(theory: &str) -> &'static [&'static str] {
    match theory {
        "lean4" => &BACKENDS,
        llvtp_theory::rocq::THEORY => &["rocq"],
        llvtp_theory::agda::THEORY => &["agda"],
        _ => &[],
    }
}

/// Why a checker cannot be used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BackendError {
    Unknown(String),
    Toolchain(ToolchainError),
    /// Why this prover cannot be used.
    Prover(&'static str, String),
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown(name) => write!(f, "unknown checker {name}"),
            Self::Toolchain(error) => write!(f, "{error}"),
            Self::Prover(name, error) => write!(f, "{name}: {error}"),
        }
    }
}

impl std::error::Error for BackendError {}

/// What the checker with this name can tell.
pub fn capabilities(name: &str) -> Option<Capabilities> {
    match name {
        "leanchecker" => Some(LeanChecker::CAPABILITIES),
        "llvtp" => Some(Native::CAPABILITIES),
        "nanoda" => Some(Nanoda::CAPABILITIES),
        "rocq" => Some(Rocq::CAPABILITIES),
        "agda" => Some(Agda::CAPABILITIES),
        _ => None,
    }
}

/// Provers other than Lean have no usual place, so the user has to name it.
fn prefix(choice: Choice<'_>) -> Result<&Path, String> {
    match choice {
        Choice::Given(prefix) => Ok(Path::new(prefix)),
        _ => Err("the directory that it was installed into has to be given".into()),
    }
}

/// The exporter is LLVTP's own, but it has to be built for that Rocq.
fn start_rocq(choice: Choice<'_>, exporter: Option<&Path>) -> Result<Rocq, String> {
    let prefix = prefix(choice)?;
    let exporter = exporter.ok_or("the Rocq exporter's directory has to be given")?;
    Rocq::new(prefix, exporter)
}

/// Finds checkers by name. The toolchain is needed only for external ones.
pub fn backends<'a>(
    names: impl IntoIterator<Item = &'a str>,
    choice: Choice<'_>,
) -> Result<Backends<'static>, BackendError> {
    let exporter =
        std::env::var_os("LLVTP_ROCQ_EXPORTER").filter(|s| !s.is_empty()).map(PathBuf::from);
    backends_with_exporter(names, choice, exporter.as_deref())
}

/// Like [`backends`], with an explicit Rocq plugin path. Embedders can use
/// different exporters without reading or changing the process environment.
pub fn backends_with_exporter<'a>(
    names: impl IntoIterator<Item = &'a str>,
    choice: Choice<'_>,
    exporter: Option<&Path>,
) -> Result<Backends<'static>, BackendError> {
    let mut found = None;
    let mut toolchain = || match &found {
        Some(toolchain) => Ok(Toolchain::clone(toolchain)),
        None => choice.find().inspect(|new| found = Some(new.clone())),
    };
    let mut start = |name: &str| -> Result<Box<dyn Backend>, BackendError> {
        Ok(match name {
            "llvtp" => Box::new(Native),
            "leanchecker" => {
                Box::new(toolchain().and_then(LeanChecker::new).map_err(BackendError::Toolchain)?)
            }
            "nanoda" => {
                Box::new(toolchain().and_then(Nanoda::new).map_err(BackendError::Toolchain)?)
            }
            "rocq" => Box::new(
                start_rocq(choice, exporter)
                    .map_err(|error| BackendError::Prover("Rocq", error))?,
            ),
            "agda" => {
                let agda = prefix(choice).and_then(Agda::new);
                Box::new(agda.map_err(|error| BackendError::Prover("Agda", error))?)
            }
            _ => return Err(BackendError::Unknown(name.to_owned())),
        })
    };
    names.into_iter().map(&mut start).collect()
}

/// Keeps messages readable; proofs in error output can be very long.
fn excerpt(text: &str) -> String {
    const MAX: usize = 1000;
    match text.char_indices().nth(MAX) {
        None => text.to_owned(),
        Some((end, _)) => format!("{}…", &text[..end]),
    }
}

/// Whether what a prover made of the source is what the source was written for.
fn compare(
    manifest: &Manifest,
    source: &Source,
    limits: &Limits,
    export: impl BufRead,
) -> Result<(), String> {
    let cannot = |error: &dyn fmt::Display| format!("cannot compare the result: {error}");
    let module = import_whole(manifest, limits, export).map_err(|error| cannot(&error))?;
    let digests = ModuleDigests::compute(&module, limits).map_err(|error| cannot(&error))?;
    let found: BTreeSet<_> = module
        .decl_ids()
        .map(|id| (module.display_name(module.decl(id).name()), digests.decl(id).semantic_closure))
        .collect();
    let expected: BTreeSet<_> = source.declarations.iter().cloned().collect();
    if found == expected {
        return Ok(());
    }
    let names: BTreeSet<_> = found.symmetric_difference(&expected).map(|(name, _)| name).collect();
    let names: Vec<_> = names.iter().take(10).map(|name| format!("`{name}`")).collect();
    Err(format!("the source was read as something else: {}", names.join(", ")))
}

#[test]
fn comparison_observes_the_callers_limits() {
    for (manifest, export) in [
        (Manifest::rocq(), include_str!("../../../../tests/fixtures/rocq/transport.ndjson")),
        (Manifest::agda(), include_str!("../../../../tests/fixtures/agda/transport.ndjson")),
    ] {
        let limits = Limits::default();
        let module = import_whole(&manifest, &limits, export.as_bytes()).unwrap();
        let digests = ModuleDigests::compute(&module, &limits).unwrap();
        let mut emitter = crate::source::source_emitter(&manifest.theory).unwrap();
        emitter.module(&module, &digests).unwrap();
        let source = emitter.finish().unwrap();
        compare(&manifest, &source, &limits, export.as_bytes()).unwrap();
        let small = Limits { memory: 1024, ..limits };
        let error = compare(&manifest, &source, &small, export.as_bytes()).unwrap_err();
        assert!(error.contains("memory > 1024"), "{error}");
    }
}
