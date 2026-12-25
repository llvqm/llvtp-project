//! Claims about universes: that two are the same, with a proof by reflexivity, or that
//! one is large enough for a type with a field from the other.
//!
//! As for [programs](crate::programs), the two are evaluated here for many values of
//! the parameters. If the claim fails for some, it is wrong.

use serde_json::json;

use crate::random::Random;
use crate::source::{Binder, Draft, Expr, Id, Level};

/// The constants that a source needs. `PUnit` is only used if the source has it.
pub const NEEDED: [&str; 2] = ["Eq", "Eq.refl"];

/// Values of the three parameters.
type Values = [usize; 3];

/// All small values matter, because `imax` is different at 0, and values that are far
/// apart in every order.
const VALUES: [usize; 6] = [0, 1, 2, 20, 40, 60];

fn value(draft: &Draft<'_>, level: Id, params: &Values, names: &[Id; 3]) -> usize {
    let of = |level| value(draft, level, params, names);
    match draft.level(level) {
        Level::Zero => 0,
        Level::Succ(a) => of(a) + 1,
        Level::Max(a, b) => of(a).max(of(b)),
        Level::IMax(_, b) if of(b) == 0 => 0,
        Level::IMax(a, b) => of(a).max(of(b)),
        Level::Param(name) => {
            params[names.iter().position(|other| *other == name).expect("a parameter")]
        }
    }
}

fn level(draft: &mut Draft<'_>, random: &mut Random, names: &[Id; 3], depth: usize) -> Id {
    if depth == 0 || random.percent(15) {
        return match random.below(4) {
            0 => 0,
            at => draft.add_level(Level::Param(names[at - 1])),
        };
    }
    let a = level(draft, random, names, depth - 1);
    let new = match random.below(5) {
        0 | 1 => Level::Succ(a),
        2 => Level::Max(a, level(draft, random, names, depth - 1)),
        _ => Level::IMax(a, level(draft, random, names, depth - 1)),
    };
    draft.add_level(new)
}

/// The same level in other words, or nearly.
fn vary(draft: &mut Draft<'_>, random: &mut Random, names: &[Id; 3], old: Id, wrong: bool) -> Id {
    let kind = draft.level(old);
    if random.percent(70) {
        let mut inner = |level, draft: &mut Draft<'_>| vary(draft, random, names, level, wrong);
        let new = match kind {
            Level::Succ(a) => Some(Level::Succ(inner(a, draft))),
            Level::Max(a, b) => Some(Level::Max(inner(a, draft), b)),
            Level::IMax(a, b) => Some(Level::IMax(a, inner(b, draft))),
            _ => None,
        };
        if let Some(new) = new {
            return draft.add_level(new);
        }
    }
    let new = match (kind, wrong) {
        (Level::Max(a, b), false) => Level::Max(b, a),
        (Level::IMax(a, b), false) => {
            let bound = draft.add_level(Level::IMax(a, b));
            Level::Max(bound, b)
        }
        (Level::Succ(a), false) => match draft.level(a) {
            Level::Max(a, b) => {
                let (a, b) = (draft.add_level(Level::Succ(a)), draft.add_level(Level::Succ(b)));
                Level::Max(a, b)
            }
            Level::IMax(a, b) => {
                let bound = draft.add_level(Level::IMax(a, b));
                let (a, b) = (draft.add_level(Level::Succ(bound)), draft.add_level(Level::Succ(b)));
                Level::Max(a, b)
            }
            _ => Level::Max(0, old),
        },
        (_, false) => match random.below(3) {
            0 => Level::Max(old, old),
            1 => Level::IMax(old, old),
            _ => Level::Max(0, old),
        },
        (Level::Max(a, b), true) => Level::IMax(a, b),
        (Level::IMax(a, b), true) if random.percent(50) => Level::Max(a, b),
        (Level::IMax(a, b), true) => Level::IMax(b, a),
        (_, true) => match random.below(3) {
            0 => Level::Succ(old),
            1 => return draft.add_level(Level::Param(*random.pick(names))),
            _ => {
                let one = draft.add_level(Level::Succ(0));
                Level::Max(one, old)
            }
        },
    };
    draft.add_level(new)
}

/// Adds a claim. Returns the number of the declaration, and whether it is certainly
/// wrong.
pub fn claim(draft: &mut Draft<'_>, random: &mut Random) -> (usize, bool) {
    let names = ["u", "v", "w"].map(|name| draft.add_name(name));
    let depth = 1 + random.below(4);
    let left = level(draft, random, &names, depth);
    let mut right = left;
    for wrong in [false, true, false] {
        for _ in 0..random.below(3) {
            right = vary(draft, random, &names, right, wrong);
        }
    }
    let differs = |draft: &Draft<'_>, wrong: fn(usize, usize) -> bool| {
        let count = VALUES.len();
        let mut all = (0..count.pow(3)).map(|number| {
            [number, number / count, number / count.pow(2)].map(|n| VALUES[n % count])
        });
        all.any(|params| {
            let [left, right] = [left, right].map(|level| value(draft, level, &params, &names));
            wrong(left, right)
        })
    };
    match draft.source.name("PUnit") {
        Some(unit) if random.percent(50) => {
            let wrong = differs(draft, |left, right| right > left.max(1));
            (container(draft, &names, left, right, unit), wrong)
        }
        _ => {
            let wrong = differs(draft, |left, right| left != right);
            (equation(draft, &names, left, right), wrong)
        }
    }
}

/// A theorem that says that two universes are the same.
fn equation(draft: &mut Draft<'_>, names: &[Id; 3], left: Id, right: Id) -> usize {
    let above = draft.add_level(Level::Succ(left));
    let levels: Box<[Id]> = [draft.add_level(Level::Succ(above))].into();
    let [of, a, b] = [above, left, right].map(|level| draft.add(Expr::Sort(level)));
    let mut equation = |path: &str, args: &[Id]| {
        let name = draft.source.name(path).expect("`missing` was asked before");
        let start = draft.add(Expr::Const(name, levels.clone()));
        args.iter().fold(start, |f, x| draft.add(Expr::App(f, *x)))
    };
    let (statement, proof) = (equation("Eq", &[of, a, b]), equation("Eq.refl", &[of, a]));
    let name = draft.add_name("claim");
    draft.add_decl(json!({"thm": {"all": [name], "levelParams": names, "name": name,
        "type": statement, "value": proof}}))
}

/// `inductive Claim : Sort (max 1 large) | mk (x : PUnit.{small})`
fn container(draft: &mut Draft<'_>, names: &[Id; 3], large: Id, small: Id, unit: Id) -> usize {
    let one = draft.add_level(Level::Succ(0));
    let never_zero = draft.add_level(Level::Max(one, large));
    let universe = draft.add(Expr::Sort(never_zero));
    let field = draft.add(Expr::Const(unit, [small].into()));
    let own = names.map(|name| draft.add_level(Level::Param(name)));
    let [ty, ctor, rec] = ["Claim", "Claim.mk", "Claim.rec"].map(|path| draft.add_name(path));
    let itself = draft.add(Expr::Const(ty, own.into()));
    let make = draft.add(Expr::Const(ctor, own.into()));
    // Lean takes this name because `u` is taken, and compares it.
    let result = draft.add_name("u_1");
    let result_level = draft.add_level(Level::Param(result));
    let result_sort = draft.add(Expr::Sort(result_level));

    let binder = |draft: &mut Draft<'_>, name: &str| Binder {
        name: draft.add_name(name),
        info: "default".into(),
    };
    let [x, motive, mk, t] = ["x", "motive", "mk", "t"].map(|name| binder(draft, name));
    let vars = [0, 1, 2].map(|index| draft.add(Expr::Var(index)));
    let mut term = |expr| draft.add(expr);
    let ctor_type = term(Expr::Pi(x.clone(), field, itself));
    let motive_type = term(Expr::Pi(t.clone(), itself, result_sort));
    let made = term(Expr::App(make, vars[0]));
    let case = term(Expr::App(vars[1], made));
    let case = term(Expr::Pi(x.clone(), field, case));
    let end = term(Expr::App(vars[2], vars[0]));
    let end = term(Expr::Pi(t, itself, end));
    let end = term(Expr::Pi(mk.clone(), case, end));
    let rec_type = term(Expr::Pi(motive.clone(), motive_type, end));
    let value = term(Expr::App(vars[1], vars[0]));
    let value = term(Expr::Lam(x, field, value));
    let value = term(Expr::Lam(mk, case, value));
    let value = term(Expr::Lam(motive, motive_type, value));

    draft.add_decl(json!({"inductive": {
        "types": [{"all": [ty], "ctors": [ctor], "isRec": false, "isReflexive": false,
            "isUnsafe": false, "levelParams": names, "name": ty, "numIndices": 0,
            "numNested": 0, "numParams": 0, "type": universe}],
        "ctors": [{"cidx": 0, "induct": ty, "isUnsafe": false, "levelParams": names,
            "name": ctor, "numFields": 1, "numParams": 0, "type": ctor_type}],
        "recs": [{"all": [ty], "isUnsafe": false, "k": false,
            "levelParams": [result, names[0], names[1], names[2]], "name": rec,
            "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0,
            "rules": [{"ctor": ctor, "nfields": 1, "rhs": value}], "type": rec_type}]}}))
}
