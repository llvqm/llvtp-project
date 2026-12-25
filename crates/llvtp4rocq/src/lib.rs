//! Reads what the Rocq plugin in `rocq/` exports, and writes modules as Rocq source.
//!
//! This is an experiment with a small part of Rocq, see docs/rocq-profile.md. What it
//! does not cover is an error on both ways, never left out.
#![forbid(unsafe_code)]

mod emit;
mod import;
mod ndjson;

pub use emit::Emitter;
pub use import::import;
pub use llvtp_source::{EmitError, EmitSource, ImportError, Source};
