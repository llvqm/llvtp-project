use crate::term::{ExprId, NameId};

/// What every constant has: a name, universe parameters and a type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Head {
    pub name: NameId,
    pub level_params: Box<[NameId]>,
    pub ty: ExprId,
}

/// Unfolding hint. Affects checking speed only.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Safety {
    Safe = 0,
    Unsafe = 1,
    Partial = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum QuotKind {
    Type = 0,
    Ctor = 1,
    Lift = 2,
    Ind = 3,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductiveType {
    pub head: Head,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub is_unsafe: bool,
    pub all: Box<[NameId]>,
    pub ctors: Box<[NameId]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Constructor {
    pub head: Head,
    pub inductive: NameId,
    pub index: u32,
    pub num_params: u32,
    pub num_fields: u32,
    pub is_unsafe: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecursorRule {
    pub ctor: NameId,
    pub num_fields: u32,
    pub rhs: ExprId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recursor {
    pub head: Head,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub k: bool,
    pub is_unsafe: bool,
    pub all: Box<[NameId]>,
    pub rules: Box<[RecursorRule]>,
}

/// Mutually defined types with their constructors and recursors. They are one
/// declaration because they refer to each other.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductiveBlock {
    pub types: Box<[InductiveType]>,
    pub ctors: Box<[Constructor]>,
    pub recursors: Box<[Recursor]>,
}

/// A theory-specific declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtDecl {
    pub tag: u32,
    pub head: Head,
    pub exprs: Box<[ExprId]>,
    pub payload: Box<[u8]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decl {
    Axiom { head: Head, is_unsafe: bool },
    Definition { head: Head, value: ExprId, hints: Hints, safety: Safety, all: Box<[NameId]> },
    Theorem { head: Head, value: ExprId, all: Box<[NameId]> },
    Opaque { head: Head, value: ExprId, is_unsafe: bool, all: Box<[NameId]> },
    Quot { head: Head, kind: QuotKind },
    Inductive(Box<InductiveBlock>),
    Ext(Box<ExtDecl>),
}

impl Decl {
    /// The declaration's own name; for an inductive block, that of its first
    /// type.
    pub fn name(&self) -> NameId {
        match self {
            Self::Axiom { head, .. }
            | Self::Definition { head, .. }
            | Self::Theorem { head, .. }
            | Self::Opaque { head, .. }
            | Self::Quot { head, .. } => head.name,
            Self::Inductive(block) => {
                block.types.first().map_or(NameId::ANONYMOUS, |ty| ty.head.name)
            }
            Self::Ext(ext) => ext.head.name,
        }
    }

    /// The heads of all constants this declaration introduces.
    pub fn heads(&self) -> Vec<&Head> {
        match self {
            Self::Axiom { head, .. }
            | Self::Definition { head, .. }
            | Self::Theorem { head, .. }
            | Self::Opaque { head, .. }
            | Self::Quot { head, .. } => vec![head],
            Self::Inductive(block) => (block.types.iter().map(|ty| &ty.head))
                .chain(block.ctors.iter().map(|ctor| &ctor.head))
                .chain(block.recursors.iter().map(|rec| &rec.head))
                .collect(),
            Self::Ext(ext) => vec![&ext.head],
        }
    }

    /// Every term the declaration refers to directly.
    pub fn roots(&self) -> Vec<ExprId> {
        let mut roots: Vec<ExprId> = self.heads().iter().map(|head| head.ty).collect();
        match self {
            Self::Axiom { .. } | Self::Quot { .. } => {}
            Self::Definition { value, .. }
            | Self::Theorem { value, .. }
            | Self::Opaque { value, .. } => roots.push(*value),
            Self::Inductive(block) => roots.extend(
                (block.recursors.iter()).flat_map(|rec| rec.rules.iter().map(|rule| rule.rhs)),
            ),
            Self::Ext(ext) => roots.extend(ext.exprs.iter()),
        }
        roots
    }

    /// Whether any part is marked `unsafe` or `partial`, and hence is not
    /// subject to the logic's rules.
    pub fn is_unsafe(&self) -> bool {
        match self {
            Self::Axiom { is_unsafe, .. } | Self::Opaque { is_unsafe, .. } => *is_unsafe,
            Self::Definition { safety, .. } => *safety != Safety::Safe,
            Self::Theorem { .. } | Self::Quot { .. } | Self::Ext(_) => false,
            Self::Inductive(block) => {
                block.types.iter().any(|ty| ty.is_unsafe)
                    || block.ctors.iter().any(|ctor| ctor.is_unsafe)
                    || block.recursors.iter().any(|rec| rec.is_unsafe)
            }
        }
    }

    /// Whether the declaration may mention the constants it introduces.
    pub(crate) fn may_be_recursive(&self) -> bool {
        matches!(self, Self::Inductive(_) | Self::Ext(_)) || self.is_unsafe()
    }

    /// A short, stable word for the kind of declaration.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Axiom { .. } => "axiom",
            Self::Definition { .. } => "definition",
            Self::Theorem { .. } => "theorem",
            Self::Opaque { .. } => "opaque",
            Self::Quot { .. } => "quot",
            Self::Inductive(_) => "inductive",
            Self::Ext(_) => "ext",
        }
    }
}
