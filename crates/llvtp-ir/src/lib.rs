//! The LLVTP intermediate representation.
//!
//! A [`Module`] is an immutable, hash-consed DAG of names, universe levels and
//! terms, plus an ordered list of declarations. Every module is *canonical*:
//! two modules with the same content have the same tables, and therefore the
//! same [`encode`]d bytes. Nothing in this crate decides whether a proof is
//! correct; it only guarantees that what was stored is what is read back.
//!
//! A module may use declarations of others, which it names by digest. A
//! [`Library`] links modules without keeping their terms, so a large
//! development can be split and processed one module at a time.
#![forbid(unsafe_code)]

mod builder;
mod closed;
mod containers;
mod decl;
mod decode;
mod digest;
mod encode;
mod error;
mod layout;
mod library;
mod limits;
mod module;
mod term;
mod text;

pub use builder::{ModuleBuilder, is_numeral};
pub use closed::ClosedTerm;
pub use containers::{Containers, ReadError};
pub use decl::{
    Constructor, Decl, ExtDecl, Head, Hints, InductiveBlock, InductiveType, QuotKind, Recursor,
    RecursorRule, Safety,
};
pub use decode::{Container, decode};
pub use digest::{DeclDigests, Dep, Digest, ModuleDigests, sha256};
pub use encode::{OptionalSection, encode, encode_with, encode_within};
pub use error::IrError;
pub use library::{Library, Mark};
pub use limits::Limits;
pub use module::{DeclKey, Import, Meta, Module, NameIndex, shorten, unquoted};
pub use term::{
    BinderInfo, DeclId, Expr, ExprId, ExtChild, ExtId, ExtNode, ImportId, Level, LevelId, LevelsId,
    LinkedId, Name, NameId, StrId,
};
pub use text::{printable, printable_lines};

/// Proof ABI version of containers, frozen since 1.0. A new minor version adds
/// things that older readers must not overlook, and is written only into
/// containers that have them. So a reader takes its own major version with any
/// minor version up to its own.
pub const ABI_VERSION: (u16, u16) = (1, 0);

/// IR version. Minor versions only add node and declaration kinds, and follow
/// the same rule.
pub const IR_VERSION: (u16, u16) = (1, 0);

#[cfg(test)]
mod tests;
