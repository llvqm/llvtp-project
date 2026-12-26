//! Reads what the Rocq plugin in `rocq/` exports, and writes modules as Rocq source.
//!
//! The supported subset of Rocq is defined in docs/rocq-profile.md.
//! Unsupported constructs are reported on both paths.
#![forbid(unsafe_code)]

mod emit;
mod import;
mod ndjson;

pub use emit::Emitter;
pub use import::import;
pub use llvtp_source::{EmitError, EmitSource, ImportError, ImportErrorKind, Source};
