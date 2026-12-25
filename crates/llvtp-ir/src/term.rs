macro_rules! id {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub(crate) u32);

        impl $name {
            /// Position in the corresponding table.
            pub fn index(self) -> usize {
                self.0 as usize
            }

            /// The raw table index, as stored in a container.
            pub fn raw(self) -> u32 {
                self.0
            }
        }
    };
}

id!(
    /** An interned string. */
    StrId
);
id!(
    /** An interned hierarchical name. */
    NameId
);
id!(
    /** An interned universe level. */
    LevelId
);
id!(
    /** An interned list of universe levels. Not part of the container. */
    LevelsId
);
id!(
    /** An interned term. */
    ExprId
);
id!(
    /** An interned extension node. Not part of the container. */
    ExtId
);
id!(
    /** A declaration, in module order. */
    DeclId
);
id!(
    /** A declaration of another module that this module uses. */
    ImportId
);
id!(
    /** A declaration in a [`crate::Library`], counted over all its modules. */
    LinkedId
);

impl NameId {
    pub const ANONYMOUS: Self = Self(0);
}

impl LevelId {
    pub const ZERO: Self = Self(0);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Name {
    Anonymous,
    Str(NameId, StrId),
    Num(NameId, u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

/// How a binder's argument is supplied in source code. Irrelevant to checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum BinderInfo {
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

impl BinderInfo {
    pub(crate) fn from_u8(value: u8) -> Option<Self> {
        Some(match value {
            0 => Self::Default,
            1 => Self::Implicit,
            2 => Self::StrictImplicit,
            3 => Self::InstImplicit,
            _ => return None,
        })
    }
}

/// A term node. Variables are de Bruijn indices; there are no free variables
/// or metavariables.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Expr {
    BVar(u32),
    Sort(LevelId),
    Const(NameId, LevelsId),
    App(ExprId, ExprId),
    Lam {
        name: NameId,
        info: BinderInfo,
        ty: ExprId,
        body: ExprId,
    },
    Pi {
        name: NameId,
        info: BinderInfo,
        ty: ExprId,
        body: ExprId,
    },
    Let {
        name: NameId,
        nondep: bool,
        ty: ExprId,
        value: ExprId,
        body: ExprId,
    },
    /// A natural number literal, as canonical decimal digits.
    NatLit(StrId),
    StrLit(StrId),
    Proj {
        type_name: NameId,
        index: u32,
        value: ExprId,
    },
    /// A constructor owned by a theory rather than by the IR.
    Ext(ExtId),
}

/// A theory-specific term constructor. The IR knows only its children and how
/// many variables it binds in each, which is enough to check closedness.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExtNode {
    pub tag: u32,
    pub children: Box<[ExtChild]>,
    pub payload: Box<[u8]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExtChild {
    /// Number of variables the constructor binds in this child.
    pub binders: u32,
    pub expr: ExprId,
}
