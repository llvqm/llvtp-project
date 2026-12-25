//! Constants.

use std::ops::Deref;
use std::sync::Arc;

use crate::store::{Base, BaseBuilder, Name, Term};

/// Which definition to unfold first. Affects speed only.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Hint {
    Opaque,
    Abbrev,
    Regular(u32),
}

impl Hint {
    /// How eagerly to unfold: of two constants the one with the larger number
    /// comes first.
    pub fn priority(self) -> u64 {
        match self {
            Self::Opaque => 0,
            Self::Regular(height) => 1 + u64::from(height),
            Self::Abbrev => u64::MAX,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum QuotPart {
    Type,
    Ctor,
    Lift,
    Ind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Inductive {
    pub params: u32,
    pub indices: u32,
    pub nested: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub all: Box<[Name]>,
    pub ctors: Box<[Name]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Ctor {
    pub inductive: Name,
    pub index: u32,
    pub params: u32,
    pub fields: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Rule {
    pub ctor: Name,
    pub fields: u32,
    pub value: Term,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Recursor {
    pub params: u32,
    pub indices: u32,
    pub motives: u32,
    pub minors: u32,
    pub k: bool,
    pub all: Box<[Name]>,
    pub rules: Box<[Rule]>,
}

impl Recursor {
    /// Position of the argument that is taken apart.
    pub fn major(&self) -> usize {
        self.params as usize + self.motives as usize + self.minors as usize + self.indices as usize
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Kind {
    Axiom,
    Definition { value: Term, hint: Hint },
    Theorem { value: Term },
    Opaque { value: Term },
    Quot(QuotPart),
    Inductive(Inductive),
    Ctor(Ctor),
    Recursor(Recursor),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Constant {
    pub name: Name,
    pub params: Box<[Name]>,
    pub ty: Term,
    pub kind: Kind,
}

impl Constant {
    /// What the constant may be replaced by.
    pub fn unfolding(&self) -> Option<(Term, Hint)> {
        match self.kind {
            Kind::Definition { value, hint } => Some((value, hint)),
            Kind::Theorem { value } => Some((value, Hint::Opaque)),
            _ => None,
        }
    }
}

/// A constant that was loaded, or one that exists only while an inductive type
/// is being checked.
#[derive(Debug, Clone)]
pub(crate) enum Found<'a> {
    Loaded(&'a Constant),
    Temporary(Arc<Constant>),
}

impl Deref for Found<'_> {
    type Target = Constant;
    fn deref(&self) -> &Constant {
        match self {
            Self::Loaded(constant) => constant,
            Self::Temporary(constant) => constant,
        }
    }
}

macro_rules! known {
    ($($field:ident $path:literal,)*) => {
        /// The constants that the rules mention by name.
        #[derive(Debug, Clone, Copy)]
        pub(crate) struct Known { $(pub $field: Name,)* }

        impl Known {
            #[cfg(test)]
            const PATHS: &[&str] = &[$($path),*];

            pub fn new(base: &mut BaseBuilder) -> Self {
                Self { $($field: base.path($path),)* }
            }
        }
    };
}

known! {
    nat "Nat",
    nat_zero "Nat.zero",
    nat_succ "Nat.succ",
    nat_add "Nat.add",
    nat_sub "Nat.sub",
    nat_mul "Nat.mul",
    nat_pow "Nat.pow",
    nat_gcd "Nat.gcd",
    nat_div "Nat.div",
    nat_mod "Nat.mod",
    nat_beq "Nat.beq",
    nat_ble "Nat.ble",
    nat_land "Nat.land",
    nat_lor "Nat.lor",
    nat_xor "Nat.xor",
    nat_shift_left "Nat.shiftLeft",
    nat_shift_right "Nat.shiftRight",
    bool_true "Bool.true",
    bool_false "Bool.false",
    char "Char",
    char_of_nat "Char.ofNat",
    list_nil "List.nil",
    list_cons "List.cons",
    string "String",
    string_of_list "String.ofList",
    eager_reduce "eagerReduce",
    eq "Eq",
    quot "Quot",
    quot_mk "Quot.mk",
    quot_lift "Quot.lift",
    quot_ind "Quot.ind",
    opt_param "optParam",
    auto_param "autoParam",
    out_param "outParam",
    semi_out_param "semiOutParam",
    nested "_nested",
}

/// A declaration, by the positions of its constants.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Declaration {
    /// One constant of any other kind.
    Single(u32),
    Inductive {
        types: Box<[u32]>,
        ctors: Box<[u32]>,
        recursors: Box<[u32]>,
    },
    /// Known to be wrong since it was loaded.
    Broken {
        name: Name,
        reason: String,
    },
}

/// All modules, ready to be checked.
#[derive(Debug)]
pub(crate) struct Environment {
    pub base: Base,
    pub known: Known,
    pub constants: Vec<Constant>,
    /// For every constant, the position of its declaration.
    pub declared_by: Vec<u32>,
    /// For every name, one more than the position of its constant, or zero.
    pub by_name: Vec<u32>,
    pub declarations: Vec<Declaration>,
}

impl Environment {
    /// The constant and the position of its declaration.
    #[inline]
    pub fn find(&self, name: Name) -> Option<(&Constant, u32)> {
        let at = (*self.by_name.get(name.0 as usize)?).checked_sub(1)? as usize;
        Some((&self.constants[at], self.declared_by[at]))
    }
}

#[cfg(test)]
mod tests {
    use llvtp_theory::{Manifest, Role};

    use super::*;

    /// A module could give another meaning to a constant that is recognised by name,
    /// so the audit compares each with a pin. See "Pins" in docs/theory-abi.md for why
    /// these need none.
    #[test]
    fn known_constants_are_pinned() {
        let exceptions = ["optParam", "autoParam", "outParam", "semiOutParam", "_nested"];
        let manifest = Manifest::lean4();
        for revision in &manifest.revisions {
            let pins: Vec<&str> = (manifest.pins(Role::Primitive, revision.number))
                .map(|pin| pin.name.as_str())
                .collect();
            for path in Known::PATHS {
                assert_ne!(pins.contains(path), exceptions.contains(path), "{path}");
            }
        }
    }
}
