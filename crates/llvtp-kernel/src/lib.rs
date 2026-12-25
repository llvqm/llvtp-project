//! Checking modules.
//!
//! LLVTP does not have a type checker of its own yet. It audits modules, then
//! writes them out again and hands that text to one or more external checkers.
//! They see exactly what is stored, never the text the modules came from.
#![forbid(unsafe_code)]

mod backend;
mod backends;
mod cert;
mod check;
mod env;
mod output;
mod process;
mod source;
mod toolchain;

pub use backend::{Backend, Capabilities, FinishedExport, Job, LeanExport, Verdict};
pub use backends::{leanchecker::LeanChecker, nanoda::Nanoda};
pub use cert::{CertError, Certificate, CertifiedChecker};
pub use check::{Backends, CheckOptions, CheckerResult, Outcome, Report, check};
pub use env::{EnvError, Environment};
pub use output::Output;
pub use source::{Files, Input, LoadError, LoadOptions, Loaded, Modules};
pub use toolchain::{Toolchain, ToolchainError};
