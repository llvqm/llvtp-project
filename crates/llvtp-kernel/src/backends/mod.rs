pub(crate) mod leanchecker;
pub(crate) mod nanoda;
pub(crate) mod native;

use std::fmt;

use crate::backend::{Backend, Capabilities};
use crate::check::Backends;
use crate::toolchain::{Choice, Toolchain, ToolchainError};
use leanchecker::LeanChecker;
use nanoda::Nanoda;
use native::Native;

/// Names of all checkers. The first one is the default.
pub const BACKENDS: [&str; 3] = ["leanchecker", "llvtp", "nanoda"];

/// Why a checker cannot be used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BackendError {
    Unknown(String),
    Toolchain(ToolchainError),
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown(name) => write!(f, "unknown checker {name}"),
            Self::Toolchain(error) => write!(f, "{error}"),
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
        _ => None,
    }
}

/// Finds checkers by name. The toolchain is needed only for external ones.
pub fn backends<'a>(
    names: impl IntoIterator<Item = &'a str>,
    toolchain: Choice<'_>,
) -> Result<Backends<'static>, BackendError> {
    let mut found = None;
    let mut toolchain = || match &found {
        Some(toolchain) => Ok(Toolchain::clone(toolchain)),
        None => toolchain.find().inspect(|new| found = Some(new.clone())),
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
