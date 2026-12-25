//! What the drafts for Rocq and Agda share.
//!
//! Both provers read only source and their own compiled files. So modules are written
//! as source, the prover checks it, and what it made of it is exported again and
//! compared. This crate has the parts of that which do not depend on the prover.
#![forbid(unsafe_code)]

mod lines;
mod text;

pub use lines::{ImportError, Lines, get, push, read};
pub use text::{Draft, EmitError, EmitSource, Language, MAX_DEPTH, MAX_WORK, Source, Text, cannot};
