//! Wrong proofs, to compare what checkers say about them.
//!
//! That a checker accepts correct proofs says little. What matters is that it
//! rejects all others. This makes many exports that are wrong, or very probably
//! so, and asks LLVTP's checker, Lean's kernel and nanoda about each of them.
//! `docs/wrong-proofs.md` describes what was found.
//!
//! This crate is only for tests. Nothing else depends on it.
#![forbid(unsafe_code)]

pub mod attacks;
pub mod damage;
pub mod judge;
pub mod programs;
pub mod random;
pub mod source;
pub mod universes;

use random::Random;
use source::{Draft, Source};

/// Ways to make a case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Damage,
    Programs,
    Universes,
}

pub const KINDS: [(Kind, &str); 3] =
    [(Kind::Damage, "damage"), (Kind::Programs, "programs"), (Kind::Universes, "universes")];

/// A file to ask checkers about.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Case {
    pub what: String,
    pub export: String,
    /// Whether no checker may accept it. If this is `false`, nothing is known.
    pub wrong: bool,
}

/// A constant that cases of a kind may need and that the source does not have. Damage
/// only needs what is there.
pub fn missing(source: &Source, kind: Kind) -> Option<&'static str> {
    let has = |path: &&str| source.name(path).and_then(|name| source.declaring(name)).is_some();
    match kind {
        Kind::Damage => None,
        Kind::Programs => programs::needed().find(|path| !has(path)),
        Kind::Universes => universes::NEEDED.into_iter().find(|path| !has(path)),
    }
}

/// Makes a case. The same numbers always give the same case. Nothing may be
/// [`missing`] from the source.
pub fn case(source: &Source, kind: Kind, seed: u64, number: u64) -> Case {
    let mut random = Random::new(seed, number);
    let mut draft = Draft::new(source);
    let (at, what, wrong) = match kind {
        Kind::Damage => {
            let (at, what) = damage::damage(&mut draft, &mut random);
            (at, what, false)
        }
        Kind::Programs => {
            let (at, wrong) = programs::equation(&mut draft, &mut random);
            (at, "equation between programs".into(), wrong)
        }
        Kind::Universes => {
            let (at, wrong) = universes::claim(&mut draft, &mut random);
            (at, "claim about universes".into(), wrong)
        }
    };
    Case { what, export: draft.write(&[at]), wrong }
}
