use std::fmt;

use crate::text::printable;

/// Everything that can go wrong while building, reading or digesting a module.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum IrError {
    /// A configured resource limit was reached.
    Limit { what: &'static str, limit: u64 },
    /// A table entry refers to an entry that does not exist yet.
    BadReference { what: &'static str, id: u32 },
    /// A declaration contains a variable that no binder binds.
    OpenTerm { decl: String },
    /// A constant is used before it is declared, or never declared.
    UnknownConstant { decl: String, constant: String },
    /// Two declarations introduce the same constant.
    DuplicateConstant { constant: String },
    /// No earlier module declares a constant that a module imports.
    MissingImport { constant: String },
    /// An earlier module declares an imported constant, but differently.
    ImportMismatch { constant: String },
    /// Modules of different theories or revisions cannot be linked.
    MixedTheories { expected: String, found: String },
    /// A value is outside its domain, such as a non-canonical numeral.
    Invalid { what: &'static str, detail: String },
    /// The input is not an LLVTP container.
    NotAContainer,
    /// The container was written for another ABI, IR or digest version.
    UnsupportedVersion { what: &'static str, found: String },
    /// The container has a required section this reader does not know.
    UnknownSection { kind: u32 },
    /// A stored digest does not match the stored bytes.
    DigestMismatch { what: &'static str },
    /// The container is structurally malformed.
    Malformed { what: &'static str, offset: u64 },
    /// The container is well formed but not in canonical form.
    NotCanonical { what: &'static str },
}

impl fmt::Display for IrError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit { what, limit } => write!(f, "resource limit reached: {what} > {limit}"),
            Self::BadReference { what, id } => {
                write!(f, "{what} {id} is not defined at this point")
            }
            Self::OpenTerm { decl } => write!(f, "`{decl}` contains an unbound variable"),
            Self::UnknownConstant { decl, constant } => {
                write!(f, "`{decl}` uses `{constant}`, which is not declared before it")
            }
            Self::DuplicateConstant { constant } => write!(f, "`{constant}` is declared twice"),
            Self::MissingImport { constant } => {
                write!(f, "`{constant}` is imported, but no module given before declares it")
            }
            Self::ImportMismatch { constant } => {
                write!(f, "the module was made for another declaration of `{constant}`")
            }
            Self::MixedTheories { expected, found } => {
                let (found, expected) = (printable(found), printable(expected));
                write!(f, "a module of theory {found} cannot be used with modules of {expected}")
            }
            Self::Invalid { what, detail } => write!(f, "invalid {what}: {}", printable(detail)),
            Self::NotAContainer => write!(f, "not an LLVTP container"),
            Self::UnsupportedVersion { what, found } => write!(f, "unsupported {what}: {found}"),
            Self::UnknownSection { kind } => write!(f, "unknown required section {kind:#x}"),
            Self::DigestMismatch { what } => write!(f, "digest mismatch in {what}"),
            Self::Malformed { what, offset } => write!(f, "malformed {what} at byte {offset}"),
            Self::NotCanonical { what } => write!(f, "container is not canonical: {what}"),
        }
    }
}

impl std::error::Error for IrError {}
