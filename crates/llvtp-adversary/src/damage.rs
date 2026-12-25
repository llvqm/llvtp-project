//! Random damage to one declaration of a library.
//!
//! Whether the result is still correct is not known: some changes are harmless.
//! So the checkers can only be compared with each other.

use serde_json::{Value, json};

use crate::random::Random;
use crate::source::{Draft, Expr, Id, Level, Source, constants, id, list, parts, roots};

/// Changes a random declaration, and returns its number and what was done.
pub fn damage(draft: &mut Draft<'_>, random: &mut Random) -> (usize, String) {
    loop {
        let at = random.below(draft.source.decls().len());
        // Many attempts are needed for a declaration without a value.
        if let Some(what) = change(draft, random, at) {
            let old = &draft.source.decls()[at];
            let name = draft.source.path(id(&constants(old)[0]["name"]));
            return (at, format!("{} {name}: {what}", parts(old).0));
        }
    }
}

fn change(draft: &mut Draft<'_>, random: &mut Random, at: usize) -> Option<String> {
    let mut decl = draft.decl(at).clone();
    let what = match parts(&decl).0 {
        "inductive" if random.percent(25) => record(random, &mut decl)?,
        "thm" | "def" | "opaque" if random.percent(8) => header(random, &mut decl)?,
        "thm" | "def" | "opaque" if random.percent(10) => {
            other_proof(draft.source, random, &mut decl, at)?
        }
        _ if random.percent(20) => everywhere(draft, random, &mut decl, at)?,
        _ => somewhere(draft, random, &mut decl, at)?,
    };
    if decl == *draft.decl(at) {
        return None;
    }
    draft.change(at, decl);
    Some(what)
}

/// Changes a number, a flag or a list that is recorded about a type.
fn record(random: &mut Random, decl: &mut Value) -> Option<String> {
    let block = &mut decl["inductive"];
    let group = *random.pick(&["types", "ctors", "recs", "recs"]);
    let parts = block[group].as_array_mut()?;
    if parts.is_empty() {
        return None;
    }
    let at = random.below(parts.len());
    if random.percent(5) {
        parts.remove(at);
        return Some(format!("{group} without one"));
    }
    let part = parts[at].as_object_mut()?;
    let keys: Vec<String> = part.keys().filter(|key| *key != "type").cloned().collect();
    let key = random.pick(&keys).clone();
    if key == "rules" && random.percent(60) {
        let rules = part[&key].as_array_mut()?;
        if rules.is_empty() {
            return None;
        }
        let other = random.pick(rules).clone();
        let at = random.below(rules.len());
        let rule = &mut rules[at];
        let entry = *random.pick(&["ctor", "nfields", "rhs"]);
        rule[entry] = match entry {
            "nfields" => near(random, &rule[entry]),
            _ => other[entry].clone(),
        };
        return Some(format!("{group} {key} {entry}"));
    }
    if !alter(random, &mut part[&key]) {
        return None;
    }
    Some(format!("{group} {key}"))
}

fn near(random: &mut Random, number: &Value) -> Value {
    let number = number.as_u64().expect("a number");
    if random.percent(50) { (number + 1).into() } else { number.saturating_sub(1).into() }
}

/// Changes a value other than a name or a term, or returns `false`.
fn alter(random: &mut Random, value: &mut Value) -> bool {
    match value {
        Value::Bool(flag) => *flag = !*flag,
        Value::Number(_) => *value = near(random, value),
        Value::Array(items) if !items.is_empty() => match random.below(4) {
            0 => items.reverse(),
            1 => drop(items.pop()),
            2 => drop(items.remove(0)),
            _ => {
                let item = random.pick(items).clone();
                items.push(item);
            }
        },
        _ => return false,
    }
    true
}

/// Changes something about a declaration other than its terms.
fn header(random: &mut Random, decl: &mut Value) -> Option<String> {
    let (kind, mut body) = (parts(decl).0.to_owned(), parts(decl).1.clone());
    if random.percent(40) {
        alter(random, &mut body["levelParams"]);
        decl[&kind] = body;
        return Some("universe parameters".into());
    }
    match kind.as_str() {
        "def" if random.percent(50) => {
            let depth = random.below(40);
            let hints = [json!("abbrev"), json!("opaque"), json!({"regular": depth})];
            decl["def"]["hints"] = random.pick(&hints).clone();
            Some("hints".into())
        }
        "thm" => {
            body["hints"] = "abbrev".into();
            body["safety"] = "safe".into();
            *decl = json!({"def": body});
            Some("theorem to definition".into())
        }
        "def" => {
            let body = body.as_object_mut()?;
            body.remove("hints");
            body.remove("safety");
            let to = if random.percent(50) { "thm" } else { "opaque" };
            if to == "opaque" {
                body.insert("isUnsafe".into(), false.into());
            }
            *decl = json!({to: body});
            Some(format!("definition to {to}"))
        }
        _ => None,
    }
}

/// Uses the value or the type of another declaration.
fn other_proof(
    source: &Source,
    random: &mut Random,
    decl: &mut Value,
    at: usize,
) -> Option<String> {
    let kind = parts(decl).0.to_owned();
    let (other, body) = parts(&source.decls()[random.below(at.max(1))]);
    let params = |body: &Value| list(&body["levelParams"]).len();
    if other == "inductive" || params(body) != params(&decl[&kind]) {
        return None;
    }
    let key = if random.percent(70) { "value" } else { "type" };
    decl[&kind][key] = body.get(key)?.clone();
    // The names of the parameters have to fit, or this would not get far.
    if params(body) > 0 && body["levelParams"] != decl[&kind]["levelParams"] {
        return None;
    }
    Some(format!("other {key}"))
}

/// Replaces a closed term, or a constant, everywhere in the declaration, so that
/// its parts still belong together.
fn everywhere(
    draft: &mut Draft<'_>,
    random: &mut Random,
    decl: &mut Value,
    at: usize,
) -> Option<String> {
    let roots = roots(decl);
    let ids: Vec<Id> = roots.iter().map(|root| id(decl.pointer(root).expect("a root"))).collect();
    let terms = draft.subterms(&ids);
    let closed: Vec<Id> = terms.into_iter().filter(|term| draft.loose(*term) == 0).collect();
    let from = *random.pick(&closed);
    let to = if random.percent(35) {
        *random.pick(&closed)
    } else {
        damaged(draft, random, from, &closed, at)?.0
    };
    if from == to || draft.loose(to) > 0 {
        return None;
    }
    for (root, old) in roots.iter().zip(ids) {
        let new = draft.replace(old, from, to);
        *decl.pointer_mut(root).expect("a root") = new.into();
    }
    Some("everywhere".into())
}

/// Changes a term at one place.
fn somewhere(
    draft: &mut Draft<'_>,
    random: &mut Random,
    decl: &mut Value,
    at: usize,
) -> Option<String> {
    let roots = roots(decl);
    let ids: Vec<Id> = roots.iter().map(|root| id(decl.pointer(root).expect("a root"))).collect();
    // Prefer the proof to the statement: this is where a mistake matters.
    let which = if random.percent(60) { roots.len() - 1 } else { random.below(roots.len()) };
    let depth = *random.pick(&[0, 1, 2, 3, 5, 8, 12, 20, 40]);
    let (mut path, mut term, mut binders) = (Vec::new(), ids[which], 0);
    while path.len() < depth {
        let children = draft.expr(term).children();
        if children.is_empty() {
            break;
        }
        let child = random.below(children.len());
        binders += draft.expr(term).binds(child);
        path.push((term, child));
        term = children[child];
    }
    let pool: Vec<Id> =
        draft.subterms(&ids).into_iter().filter(|id| draft.loose(*id) <= binders).collect();
    let (mut new, what) = damaged(draft, random, term, &pool, at)?;
    if new == term || draft.loose(new) > binders {
        return None;
    }
    for (parent, child) in path.into_iter().rev() {
        let expr = draft.expr(parent).clone();
        let mut children = expr.children();
        children[child] = new;
        new = draft.add(expr.with_children(&children));
    }
    *decl.pointer_mut(&roots[which]).expect("a root") = new.into();
    let part = roots[which].rsplit('/').next().expect("a key");
    Some(format!("{what} in {part}"))
}

fn level(draft: &mut Draft<'_>, random: &mut Random, old: Id, all: &[Id]) -> Id {
    let kind = draft.level(old);
    let (a, b) = match kind {
        Level::Max(a, b) | Level::IMax(a, b) => (a, b),
        Level::Succ(level) => (level, level),
        _ => (old, old),
    };
    let new = match random.below(7) {
        0 | 1 => Level::Succ(old),
        2 => return a,
        3 => return b,
        4 if matches!(kind, Level::Max(..)) => Level::IMax(a, b),
        4 => Level::Max(a, b),
        5 => Level::IMax(b, a),
        _ => return *random.pick(all),
    };
    draft.add_level(new)
}

/// Another term in place of one, and what kind of change it is. The terms in
/// `pool` can be used.
fn damaged(
    draft: &mut Draft<'_>,
    random: &mut Random,
    term: Id,
    pool: &[Id],
    at: usize,
) -> Option<(Id, &'static str)> {
    let expr = draft.expr(term).clone();
    if random.percent(10) {
        return Some((*random.pick(pool), "other term"));
    }
    let levels: Vec<Id> = pool
        .iter()
        .flat_map(|id| match draft.expr(*id) {
            Expr::Sort(level) => vec![*level],
            Expr::Const(_, levels) => levels.to_vec(),
            _ => vec![],
        })
        .chain([0])
        .collect();
    let (new, what) = match expr {
        Expr::Var(index) => {
            let new = if random.percent(50) { index + 1 } else { index.saturating_sub(1) };
            (Expr::Var(new), "variable")
        }
        Expr::Sort(old) => (Expr::Sort(level(draft, random, old, &levels)), "sort"),
        Expr::Const(name, used) if !used.is_empty() && random.percent(40) => {
            let mut used = used.to_vec();
            match random.below(10) {
                0 => used.reverse(),
                1 => drop(used.pop()),
                _ => {
                    let at = random.below(used.len());
                    used[at] = level(draft, random, used[at], &levels);
                }
            }
            (Expr::Const(name, used.into()), "levels")
        }
        Expr::Const(name, used) => {
            // With another constant of the same type, only computing shows the
            // difference.
            let source = draft.source;
            let alike: Vec<Id> = (source.alike(name).iter().copied())
                .filter(|other| *other != name && source.declaring(*other) < Some(at))
                .collect();
            if !alike.is_empty() && random.percent(80) {
                (Expr::Const(*random.pick(&alike), used), "constant of the same type")
            } else {
                let other = draft.expr(*random.pick(pool)).clone();
                if !matches!(other, Expr::Const(..)) {
                    return None;
                }
                (other, "constant")
            }
        }
        Expr::App(f, x) => match (random.below(6), draft.expr(f).clone()) {
            (0, _) => return Some((f, "function only")),
            (1, _) => return Some((x, "argument only")),
            (2, _) => (Expr::App(term, x), "argument twice"),
            (3 | 4, Expr::App(g, y)) => {
                let inner = draft.add(Expr::App(g, x));
                (Expr::App(inner, y), "arguments swapped")
            }
            _ => (Expr::App(f, *random.pick(pool)), "other argument"),
        },
        Expr::Lam(ref binder, ty, body) | Expr::Pi(ref binder, ty, body) => {
            let is_lam = matches!(expr, Expr::Lam(..));
            match random.below(5) {
                0 if is_lam => (Expr::Pi(binder.clone(), ty, body), "function to type"),
                0 => (Expr::Lam(binder.clone(), ty, body), "type to function"),
                1 => return Some((body, "body only")),
                2 => return Some((ty, "domain only")),
                3 => match draft.expr(body).clone() {
                    Expr::Lam(second, next, body) if is_lam && draft.loose(next) == 0 => {
                        let inner = draft.add(Expr::Lam(binder.clone(), ty, body));
                        (Expr::Lam(second, next, inner), "binders swapped")
                    }
                    Expr::Pi(second, next, body) if !is_lam && draft.loose(next) == 0 => {
                        let inner = draft.add(Expr::Pi(binder.clone(), ty, body));
                        (Expr::Pi(second, next, inner), "binders swapped")
                    }
                    _ => return None,
                },
                _ => (expr.with_children(&[*random.pick(pool), body]), "other domain"),
            }
        }
        Expr::Let(name, nondep, ty, value, body) => match random.below(4) {
            0 => return Some((body, "body only")),
            1 => (Expr::Let(name, nondep, value, ty, body), "type and value swapped"),
            2 => (Expr::Let(name, nondep, ty, *random.pick(pool), body), "other value"),
            _ => (Expr::Let(name, !nondep, ty, value, body), "kind of definition"),
        },
        Expr::Nat(digits) => {
            let number: u128 = digits.parse().ok()?;
            let new = match random.below(4) {
                0 => 0,
                1 => number.checked_add(1)?,
                2 => number.saturating_sub(1),
                _ => number.checked_mul(2)?,
            };
            (Expr::Nat(new.to_string().into()), "number")
        }
        Expr::Text(text) => (Expr::Text(format!("{text}x").into()), "text"),
        Expr::Proj(name, index, value) => match random.below(4) {
            0 => (Expr::Proj(name, index + 1, value), "field"),
            1 => (Expr::Proj(name, index.saturating_sub(1), value), "field"),
            2 => {
                let other = draft.expr(*random.pick(pool)).clone();
                let Expr::Const(other, _) = other else { return None };
                (Expr::Proj(other, index, value), "structure")
            }
            _ => return Some((value, "structure only")),
        },
    };
    Some((draft.add(new), what))
}
