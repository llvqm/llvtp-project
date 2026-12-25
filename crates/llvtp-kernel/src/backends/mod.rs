pub(crate) mod leanchecker;
pub(crate) mod nanoda;
pub(crate) mod native;
pub(crate) mod rocq;

use std::fmt;
use std::path::{Path, PathBuf};

use crate::backend::{Backend, Capabilities};
use crate::check::Backends;
use crate::toolchain::{Choice, Toolchain, ToolchainError};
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
        _ => &[],
    }
}

/// Why a checker cannot be used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BackendError {
    Unknown(String),
    Toolchain(ToolchainError),
    Rocq(String),
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown(name) => write!(f, "unknown checker {name}"),
            Self::Toolchain(error) => write!(f, "{error}"),
            Self::Rocq(error) => write!(f, "Rocq: {error}"),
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
        _ => None,
    }
}

/// Rocq has no usual place, so the user has to name it. The exporter is LLVTP's own,
/// but it has to be built for that Rocq.
fn start_rocq(choice: Choice<'_>) -> Result<Rocq, String> {
    let Choice::Given(prefix) = choice else {
        return Err("the directory that it was installed into has to be given".into());
    };
    let exporter = std::env::var_os("LLVTP_ROCQ_EXPORTER").map(PathBuf::from);
    let exporter = exporter.ok_or("LLVTP_ROCQ_EXPORTER has to name the exporter's directory")?;
    Rocq::new(Path::new(prefix), &exporter)
}

/// Finds checkers by name. The toolchain is needed only for external ones.
pub fn backends<'a>(
    names: impl IntoIterator<Item = &'a str>,
    choice: Choice<'_>,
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
            "rocq" => Box::new(start_rocq(choice).map_err(BackendError::Rocq)?),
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
