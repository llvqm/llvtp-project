//! Checking modules.
//!
//! LLVTP audits modules and then runs one or more type checkers on them. One
//! is part of LLVTP and works on the modules themselves. The others are external
//! programs, for which the modules are written out again. They see exactly what
//! is stored, never the text the modules came from.
#![forbid(unsafe_code)]

mod backend;
mod backends;
mod cert;
mod check;
mod env;
mod output;
mod process;
mod source;
mod terms;
mod toolchain;

pub use backend::{Backend, Capabilities, FinishedExport, Form, Job, LeanExport, Verdict};
pub use backends::{
    BACKENDS, BackendError, agda::Agda, backends, backends_with_exporter, capabilities, checkers,
    leanchecker::LeanChecker, nanoda::Nanoda, native::Native, rocq::Rocq,
};
pub use cert::{CertError, Certificate, CertifiedChecker};
pub use check::{Backends, CheckOptions, CheckerResult, Outcome, Report, check};
pub use env::{EnvError, Environment, write_prover_source};
pub use output::Output;
pub use source::{Files, Input, LoadError, LoadOptions, Loaded, Modules, source_emitter};
pub use terms::TermError;
pub use toolchain::{Choice, Toolchain, ToolchainError};
