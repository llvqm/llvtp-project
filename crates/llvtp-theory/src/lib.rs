//! Theory profiles.
//!
//! A theory revision says which rules a proof was checked under. This crate
//! holds what LLVTP itself must know about a theory: which node kinds it uses,
//! which producer versions implement which revision, what the constants that
//! checkers treat specially have to be, and which checkers are revoked.
#![forbid(unsafe_code)]

pub mod agda;
mod audit;
mod data;
mod inductive;
mod manifest;
pub mod rocq;
mod syntax;

pub use audit::{AuditOptions, AuditReport, Auditor, AxiomUse, PermittedAxiom, Violation};
pub use manifest::{Checker, Manifest, ManifestError, Pin, Release, Revision, Revocation, Role};
