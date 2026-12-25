//! Lean 4 frontend: reads and writes the NDJSON export format, version 3.1.
//!
//! Reading is strict. Unknown records, unknown keys, forward references,
//! out-of-sequence identifiers and unterminated input are errors, because
//! guessing would mean storing something other than what Lean exported.
#![forbid(unsafe_code)]

mod emit;
mod import;
mod ndjson;

pub use emit::{EmitError, emit};
pub use import::{ImportError, ImportErrorKind, import};

/// Recorded as the source format of imported modules.
pub const SOURCE_FORMAT: &str = "lean4export-ndjson";
