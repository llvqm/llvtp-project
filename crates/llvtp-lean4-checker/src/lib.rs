//! A type checker for the Lean 4 profile.
//!
//! It works on modules of the IR directly and shares no code with Lean or
//! nanoda. Its rules are those of Lean's kernel, whose source it follows.
//! `docs/lean4-checker.md` says what it relies on.
#![forbid(unsafe_code)]

mod ask;
mod control;
mod env;
mod equal;
mod inductive;
mod infer;
mod level;
mod load;
mod memo;
mod nat;
mod nested;
mod quotient;
mod reduce;
mod run;
mod store;
mod substitute;
#[cfg(test)]
mod vectors;

pub use ask::Problem;
pub use load::{Loader, TooLarge};
pub use run::{Options, Outcome, Program};

/// Version of the checker, as used in the theory manifest. It changes whenever
/// the checker does.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");
