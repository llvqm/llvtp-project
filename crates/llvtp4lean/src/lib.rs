//! Lean 4 frontend: reads and writes the NDJSON export format, version 3.1.
//!
//! Reading is strict. Unknown records, unknown keys, forward references,
//! out-of-sequence identifiers and unterminated input are errors, because
//! guessing would mean storing something other than what Lean exported.
//!
//! A single term is written like an export without declarations.
//!
//! Both directions work on one module at a time. What has to be remembered
//! about the others goes to temporary files where that is possible.
#![forbid(unsafe_code)]

mod emit;
mod import;
mod ndjson;
mod spill;

pub use emit::{EmitError, Emitter, emit, emit_term};
pub use import::{ImportError, ImportErrorKind, Imported, Importer, MODULE_TERMS, read_term};
pub use spill::TempDir;

/// Recorded as the source format of imported modules.
pub const SOURCE_FORMAT: &str = "lean4export-ndjson";
