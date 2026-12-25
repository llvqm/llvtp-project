//! The LLVTP intermediate representation.
//!
//! A [`Module`] is an immutable, hash-consed DAG of names, universe levels and
//! terms, plus an ordered list of declarations. Every module is *canonical*:
//! two modules with the same content have the same tables, and therefore the
//! same [`encode`]d bytes. Nothing in this crate decides whether a proof is
//! correct; it only guarantees that what was stored is what is read back.
#![forbid(unsafe_code)]

mod builder;
mod decl;
mod decode;
mod digest;
mod encode;
mod error;
mod layout;
mod limits;
mod module;
mod term;

pub use builder::ModuleBuilder;
pub use decl::{
    Constructor, Decl, ExtDecl, Head, Hints, InductiveBlock, InductiveType, QuotKind, Recursor,
    RecursorRule, Safety,
};
pub use decode::{Container, decode};
pub use digest::{DeclDigests, Digest, ModuleDigests, sha256};
pub use encode::{OptionalSection, encode, encode_with};
pub use error::IrError;
pub use limits::Limits;
pub use module::{Meta, Module, NameIndex};
pub use term::{
    BinderInfo, DeclId, Expr, ExprId, ExtChild, ExtId, ExtNode, Level, LevelId, LevelsId, Name,
    NameId, StrId,
};

/// Proof ABI version written to and required from containers. While the major
/// version is 0 the format is a draft and the minor version must match exactly.
pub const ABI_VERSION: (u16, u16) = (0, 1);

/// IR version. Minor versions only add node kinds.
pub const IR_VERSION: (u16, u16) = (1, 0);

#[cfg(test)]
mod tests;
