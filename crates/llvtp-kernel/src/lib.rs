//! Checking modules.
//!
//! LLVTP does not have a type checker of its own yet. It audits a module, then
//! writes it out again and hands that text to one or more external checkers.
//! They see exactly what is stored, never the text the module came from.
#![forbid(unsafe_code)]

mod backend;
mod backends;
mod cert;
mod check;
mod env;
mod process;
mod toolchain;

pub use backend::{Backend, Capabilities, Job, Verdict};
pub use backends::{leanchecker::LeanChecker, nanoda::Nanoda};
pub use cert::{CertError, Certificate, CertifiedChecker};
pub use check::{CheckOptions, CheckerResult, Outcome, Report, check};
pub use env::{EnvError, Environment, Loaded};
pub use process::TempDir;
pub use toolchain::{Toolchain, ToolchainError};
