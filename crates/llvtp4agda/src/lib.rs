//! Reads what the exporter in `agda/` writes, and writes modules as Agda source.
//!
//! The supported subset of Agda is defined in docs/agda-profile.md.
//! Unsupported constructs are reported on both paths.
#![forbid(unsafe_code)]

mod emit;
mod import;
mod names;
mod visibility;

pub use emit::Emitter;
pub use import::import;
pub use llvtp_source::{EmitError, EmitSource, ImportError, ImportErrorKind, Source};

/// The exporter, which is itself a module of Agda.
pub const EXPORTER: &str = include_str!("../../../agda/LlvtpExport.agda");

/// What the lines of an export begin with. Agda writes them between other messages.
pub const PREFIX: &str = "llvtp:";

/// A module that exports some definitions of a library when Agda checks it.
///
/// The names must be those of a [`Source`], or otherwise known to be names.
pub fn run<'a>(version: &str, library: &str, names: impl IntoIterator<Item = &'a str>) -> String {
    let names: String = names.into_iter().map(|name| format!("quote {name} ∷ ")).collect();
    format!(
        "module LlvtpRun where\nopen import Agda.Builtin.List\nopen import Agda.Builtin.Unit\n\
         import Agda.Builtin.Equality\nimport LlvtpExport\nimport {library}\n\
         _ : ⊤\n_ = LlvtpExport.export \"{version}\" ({names}[])\n"
    )
}
