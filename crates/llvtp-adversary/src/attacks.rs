//! Proofs that break one rule each.
//!
//! Most come from `tests/fixtures/attacks.lean`. The others cannot be written in
//! Lean, not even with a trick, so correct declarations of that file are changed
//! here. `tests/fixtures/attacks.txt` has the reason that LLVTP's checker gives for
//! each, to see that no attack fails because of something else.

use serde_json::{Value, json};

use crate::source::{Draft, Expr, Id, Level, Source, constants, id, list, roots};

/// Changes something and says which declarations to check.
type Edit = fn(&mut Draft<'_>) -> Vec<usize>;

type TextEdit = fn(&str) -> String;

fn at(draft: &Draft<'_>, path: &str) -> usize {
    let name = draft.source.name(path).unwrap_or_else(|| panic!("no name {path}"));
    draft.source.declaring(name).unwrap_or_else(|| panic!("no constant {path}"))
}

/// Changes what is recorded about a constant, and returns its declaration.
fn edit(draft: &mut Draft<'_>, path: &str, change: impl FnOnce(&mut Value)) -> usize {
    let (at, name) = (at(draft, path), draft.source.name(path));
    let mut decl = draft.decl(at).clone();
    let (_, body) = decl.as_object_mut().unwrap().iter_mut().next().unwrap();
    let parts = ["types", "ctors", "recs"];
    let found = if body.get("types").is_some() {
        let block = body.as_object_mut().unwrap().iter_mut();
        let lists = block.filter(|(key, _)| parts.contains(&key.as_str()));
        let mut all = lists.flat_map(|(_, list)| list.as_array_mut().unwrap());
        all.find(|part| Some(id(&part["name"])) == name).unwrap()
    } else {
        body
    };
    change(found);
    draft.change(at, decl);
    at
}

fn recorded(draft: &Draft<'_>, path: &str, key: &str) -> Value {
    let name = draft.source.name(path);
    let decl = draft.decl(at(draft, path));
    let mut constants = constants(decl).into_iter();
    constants.find(|part| Some(id(&part["name"])) == name).unwrap()[key].clone()
}

fn constant(draft: &mut Draft<'_>, path: &str) -> Value {
    let name = draft.add_name(path);
    json!(draft.add(Expr::Const(name, [].into())))
}

/// Gives a constant the type of another.
fn retype(draft: &mut Draft<'_>, path: &str, like: &str) -> usize {
    let ty = recorded(draft, like, "type");
    edit(draft, path, |part| part["type"] = ty)
}

/// Gives an inductive type another universe, as a level without parameters.
fn move_to(draft: &mut Draft<'_>, path: &str, universe: usize) -> usize {
    let level = crate::programs::numeral(draft, universe);
    let sort = json!(draft.add(Expr::Sort(level)));
    edit(draft, path, |part| part["type"] = sort)
}

/// Omits the last universe level wherever a declaration uses this constant.
fn fewer_levels(draft: &mut Draft<'_>, user: &str, used: Id) {
    let at = at(draft, user);
    let mut decl = draft.decl(at).clone();
    for root in roots(&decl) {
        let mut term = id(decl.pointer(&root).unwrap());
        for old in draft.subterms(&[term]) {
            if let Expr::Const(name, levels) = draft.expr(old).clone()
                && name == used
            {
                let new = draft.add(Expr::Const(name, levels[..levels.len() - 1].into()));
                term = draft.replace(term, old, new);
            }
        }
        *decl.pointer_mut(&root).unwrap() = json!(term);
    }
    draft.change(at, decl);
}

/// Replaces a term everywhere in a declaration.
fn replace_all(draft: &mut Draft<'_>, path: &str, old: Id, new: Id) -> usize {
    let at = at(draft, path);
    let mut decl = draft.decl(at).clone();
    for root in roots(&decl) {
        let term = decl.pointer_mut(&root).unwrap();
        *term = json!(draft.replace(id(term), old, new));
    }
    draft.change(at, decl);
    at
}

/// Uses one constant instead of another.
fn rename(draft: &mut Draft<'_>, mut term: Id, from: Id, to: Id) -> Id {
    for old in draft.subterms(&[term]) {
        if let Expr::Const(name, levels) = draft.expr(old).clone()
            && name == from
        {
            let new = draft.add(Expr::Const(to, levels));
            term = draft.replace(term, old, new);
        }
    }
    term
}

/// Changes a name wherever a block of inductive types records one.
fn rename_fields(value: &mut Value, from: Id, to: Id) {
    match value {
        Value::Array(list) => list.iter_mut().for_each(|value| rename_fields(value, from, to)),
        Value::Object(object) => {
            for (key, value) in object {
                match key.as_str() {
                    "name" | "ctor" | "induct" if *value == json!(from) => *value = json!(to),
                    "all" | "ctors" if value[0].is_number() => {
                        for name in value.as_array_mut().unwrap() {
                            if *name == json!(from) {
                                *name = json!(to);
                            }
                        }
                    }
                    _ => rename_fields(value, from, to),
                }
            }
        }
        _ => {}
    }
}

/// Replaces what is inside of all functions.
fn in_lambdas(draft: &mut Draft<'_>, old: Id, new: fn(&mut Draft<'_>) -> Id) -> Id {
    match draft.expr(old).clone() {
        Expr::Lam(binder, ty, body) => {
            let body = in_lambdas(draft, body, new);
            draft.add(Expr::Lam(binder, ty, body))
        }
        _ => new(draft),
    }
}

fn second(draft: &mut Draft<'_>, change: impl FnOnce(&mut Value)) -> usize {
    edit(draft, "Attack.second", change)
}

/// The attacks that are made here.
const EDITS: &[(&str, Edit)] = &[
    ("proof by itself", |draft| {
        let (falsum, itself) = (constant(draft, "False"), constant(draft, "Attack.second"));
        vec![second(draft, |part| (part["type"], part["value"]) = (falsum, itself))]
    }),
    ("proofs by each other", |draft| {
        let falsum = constant(draft, "False");
        let [a, b] = ["Attack.first", "Attack.second"].map(|path| constant(draft, path));
        let first = edit(draft, "Attack.first", |part| {
            (part["type"], part["value"]) = (falsum.clone(), b);
        });
        vec![first, second(draft, |part| (part["type"], part["value"]) = (falsum, a))]
    }),
    ("two proofs with one name", |draft| {
        let name = json!(draft.add_name("Attack.first"));
        let first = at(draft, "Attack.first");
        vec![first, second(draft, |part| part["name"] = name)]
    }),
    ("second meaning of a name", |draft| {
        let falsum = constant(draft, "False");
        let name = json!(draft.add_name("Attack.first"));
        let first = at(draft, "Attack.first");
        vec![first, second(draft, |part| (part["name"], part["type"]) = (name, falsum))]
    }),
    ("wrong value of an opaque constant", |draft| {
        let mut value = draft.decl(at(draft, "Attack.value"))["thm"].clone();
        value["isUnsafe"] = json!(false);
        vec![draft.add_decl(json!({"opaque": value}))]
    }),
    ("proof with something unsafe", |draft| unchecked(draft, "unsafe")),
    ("proof with something partial", |draft| unchecked(draft, "partial")),
    ("undeclared universe parameter", |draft| {
        vec![edit(draft, "Attack.identity", |part| part["levelParams"] = json!([]))]
    }),
    ("undeclared universe parameter of a constant", |draft| {
        let name = draft.add_name("level");
        let level = draft.add_level(Level::Param(name));
        let one = draft.add_level(Level::Succ(0));
        let mut value = id(&recorded(draft, "Attack.useOfUnit", "value"));
        for path in ["PUnit", "PUnit.unit"] {
            let name = draft.source.name(path).unwrap();
            let [old, new] = [one, level].map(|level| draft.add(Expr::Const(name, [level].into())));
            value = draft.replace(value, old, new);
        }
        vec![edit(draft, "Attack.useOfUnit", |part| part["value"] = json!(value))]
    }),
    ("type with an undeclared universe parameter", |draft| {
        for path in ["Attack.Code", "Attack.Code.mk", "Attack.Code.rec"] {
            edit(draft, path, |part| {
                part["levelParams"].as_array_mut().unwrap().pop();
            });
            let name = draft.source.name(path).unwrap();
            for user in ["Code", "code", "decode"] {
                let user = format!("Attack.{user}");
                fewer_levels(draft, &user, name);
            }
        }
        vec![at(draft, "Attack.setOfAllSets")]
    }),
    ("empty type in an undeclared universe", |draft| {
        let name = draft.add_name("level");
        let level = draft.add_level(Level::Param(name));
        let sort = json!(draft.add(Expr::Sort(level)));
        vec![edit(draft, "False", |part| part["type"] = sort)]
    }),
    ("universe parameter declared twice", |draft| {
        let list = recorded(draft, "Attack.identity", "levelParams");
        let list = json!([list[0], list[0]]);
        vec![edit(draft, "Attack.identity", |part| part["levelParams"] = list)]
    }),
    ("too few universe levels", |draft| {
        let more = json!(draft.add_name("w"));
        edit(draft, "Attack.identity", |part| {
            part["levelParams"].as_array_mut().unwrap().push(more);
        });
        vec![at(draft, "Attack.useOfIdentity")]
    }),
    ("proposition with two different proofs", |draft| {
        move_to(draft, "Attack.Two", 0);
        vec![at(draft, "Attack.twoTwos")]
    }),
    ("proposition with content", |draft| {
        move_to(draft, "Attack.Boxed", 0);
        vec![at(draft, "Attack.irrelevantContent")]
    }),
    ("too small universe", |draft| vec![move_to(draft, "Attack.Large", 1)]),
    ("proposition in a block of types", |draft| {
        move_to(draft, "Attack.There", 0);
        vec![at(draft, "Attack.oneProof")]
    }),
    ("block of propositions with content", |draft| {
        move_to(draft, "Attack.Here", 0);
        move_to(draft, "Attack.There", 0);
        vec![at(draft, "Attack.oneProof")]
    }),
    ("block in two universes", |draft| vec![move_to(draft, "Attack.There", 2)]),
    ("block with two kinds of parameters", |draft| {
        vec![retype(draft, "Attack.Right", "Attack.TypeOfRight")]
    }),
    ("block with a constructor in the wrong place", |draft| {
        vec![retype(draft, "Attack.There.a", "Attack.Here.mk")]
    }),
    ("block with a universe parameter in one type", |draft| {
        vec![more_levels(draft, "Attack.Here")]
    }),
    ("block with a universe parameter in the other type", |draft| {
        vec![more_levels(draft, "Attack.There")]
    }),
    ("block with a universe parameter in a constructor", |draft| {
        vec![more_levels(draft, "Attack.There.a")]
    }),
    ("block with a parameter in one type", |draft| {
        vec![edit(draft, "Attack.Here", |part| part["numParams"] = json!(1))]
    }),
    ("block with a parameter in the other type", |draft| {
        vec![edit(draft, "Attack.There", |part| part["numParams"] = json!(1))]
    }),
    ("block with a type that hides the other", |draft| {
        let one = json!([recorded(draft, "Attack.Here", "all")[0]]);
        vec![edit(draft, "Attack.Here", |part| part["all"] = one)]
    }),
    ("block with types in another order", |draft| {
        vec![edit(draft, "Attack.There", |part| part["all"].as_array_mut().unwrap().reverse())]
    }),
    ("block with a recursor that hides a type", |draft| {
        let one = json!([recorded(draft, "Attack.Here", "all")[0]]);
        vec![edit(draft, "Attack.There.rec", |part| part["all"] = one)]
    }),
    ("block with constructors in another order", |draft| {
        for (path, index) in [("Attack.There.a", 1), ("Attack.There.b", 0)] {
            edit(draft, path, |part| part["cidx"] = json!(index));
        }
        vec![at(draft, "Attack.There")]
    }),
    ("type in its own index", |draft| {
        let [ty, anything] =
            ["Attack.Indexed", "Attack.Anything"].map(|path| id(&constant(draft, path)));
        let own = draft.add(Expr::App(ty, anything));
        vec![replace_all(draft, "Attack.Indexed", anything, own)]
    }),
    ("parameter that is not there", |draft| {
        for path in ["Attack.Two", "Attack.Two.a", "Attack.Two.b", "Attack.Two.rec"] {
            edit(draft, path, |part| part["numParams"] = json!(1));
        }
        vec![at(draft, "Attack.Two")]
    }),
    ("parameter of an empty type that is not there", |draft| {
        edit(draft, "False.rec", |part| part["numParams"] = json!(1));
        vec![edit(draft, "False", |part| part["numParams"] = json!(1))]
    }),
    ("type with another parameter inside", |draft| {
        let [ty, nat] = ["Attack.Shifted", "Nat"].map(|path| id(&constant(draft, path)));
        let alpha = draft.add(Expr::Var(0));
        let [old, new] = [alpha, nat].map(|x| draft.add(Expr::App(ty, x)));
        let next = id(&recorded(draft, "Attack.Shifted.next", "type"));
        let next = json!(draft.replace(next, old, new));
        vec![edit(draft, "Attack.Shifted.next", |part| part["type"] = next)]
    }),
    ("type that is not one", |draft| vec![retype(draft, "Attack.Two", "Attack.first")]),
    ("constructor of another type", |draft| {
        vec![retype(draft, "Attack.Tree.leaf", "Attack.Two.a")]
    }),
    ("constructor with a known name", |draft| {
        let name = json!(draft.add_name("Nat.zero"));
        let nat = at(draft, "Nat");
        vec![nat, edit(draft, "Attack.Two.a", |part| part["name"] = name)]
    }),
    ("computation with exchanged cases", |draft| {
        let rules = recorded(draft, "Attack.Two.rec", "rules");
        edit(draft, "Attack.Two.rec", |part| {
            part["rules"][0]["rhs"] = rules[1]["rhs"].clone();
            part["rules"][1]["rhs"] = rules[0]["rhs"].clone();
        });
        vec![at(draft, "Attack.twoCases")]
    }),
    ("computation with exchanged constructors", |draft| {
        let rules = recorded(draft, "Attack.Two.rec", "rules");
        edit(draft, "Attack.Two.rec", |part| {
            part["rules"][0]["ctor"] = rules[1]["ctor"].clone();
            part["rules"][1]["ctor"] = rules[0]["ctor"].clone();
        });
        vec![at(draft, "Attack.twoCases")]
    }),
    ("proof that computes the wrong case", |draft| {
        // `fun a b motive inl inr h => inr h` instead of `inl h`.
        let rules = recorded(draft, "Or.rec", "rules");
        let old = id(&rules[0]["rhs"]);
        let new = in_lambdas(draft, old, |draft| {
            let [inr, h] = [1, 0].map(|index| draft.add(Expr::Var(index)));
            draft.add(Expr::App(inr, h))
        });
        edit(draft, "Or.rec", |part| part["rules"][0]["rhs"] = json!(new));
        vec![at(draft, "Attack.exchangedNumbers")]
    }),
    ("computation without a case", |draft| {
        vec![edit(draft, "Attack.Two.rec", |part| {
            part["rules"].as_array_mut().unwrap().pop();
        })]
    }),
    ("recursor without cases", |draft| {
        vec![retype(draft, "Attack.Two.rec", "Attack.twoWithoutCases")]
    }),
    ("recursor that ignores data", |draft| {
        edit(draft, "Attack.Single.rec", |part| part["k"] = json!(true));
        vec![at(draft, "Attack.castOfData")]
    }),
    ("recursive type that denies it", |draft| {
        edit(draft, "Attack.Chain", |part| part["isRec"] = json!(false));
        vec![at(draft, "Attack.recursiveStructure")]
    }),
    ("type that hides an index", |draft| {
        edit(draft, "Attack.Single", |part| part["numIndices"] = json!(0));
        vec![at(draft, "Attack.unitWithIndex")]
    }),
    ("constructor that hides a field", |draft| {
        vec![edit(draft, "Attack.Boxed.mk", |part| part["numFields"] = json!(0))]
    }),
    ("index that is a parameter", |draft| {
        for path in ["Attack.Single", "Attack.Single.mk", "Attack.Single.rec"] {
            edit(draft, path, |part| part["numParams"] = json!(1));
        }
        vec![at(draft, "Attack.Single")]
    }),
    ("type over another type of its block", |draft| {
        let [base, above] = ["Attack.Base", "Attack.Above"].map(|path| at(draft, path));
        let more = draft.decl(above).clone();
        let mut decl = draft.decl(base).clone();
        let both = [&decl, &more].map(|decl| decl["inductive"]["types"][0]["name"].clone());
        for key in ["types", "ctors", "recs"] {
            let mut parts = [&decl, &more].map(|decl| decl["inductive"][key].clone());
            for part in parts.iter_mut().flat_map(|part| part.as_array_mut().unwrap()) {
                if part.get("all").is_some() {
                    part["all"] = json!(both);
                }
            }
            let parts: Vec<_> = parts.iter().flat_map(list).collect();
            decl["inductive"][key] = json!(parts);
        }
        draft.change(base, decl);
        // The second type has no declaration of its own any more.
        let unrelated = draft.decl(at(draft, "Attack.second")).clone();
        draft.change(above, unrelated);
        vec![base]
    }),
    ("constructor with an equal level", |draft| {
        // `Param.{imax 0 u} α` instead of `Param.{u} α`.
        let u = id(&recorded(draft, "Attack.Param", "levelParams")[0]);
        let u = draft.add_level(Level::Param(u));
        let level = draft.add_level(Level::IMax(0, u));
        let name = draft.source.name("Attack.Param").unwrap();
        let old = draft.add(Expr::Const(name, [u].into()));
        let new = draft.add(Expr::Const(name, [level].into()));
        let ty = id(&recorded(draft, "Attack.Param.mk", "type"));
        let ty = json!(draft.replace(ty, old, new));
        vec![edit(draft, "Attack.Param.mk", |part| part["type"] = ty)]
    }),
    ("nested type with a local parameter", |draft| {
        let number = draft.source.name("Attack.someNumber").unwrap();
        let number = draft.add(Expr::Const(number, [].into()));
        let size = draft.add(Expr::Var(0));
        let ty = id(&recorded(draft, "Attack.Local.mk", "type"));
        let ty = json!(draft.replace(ty, number, size));
        vec![edit(draft, "Attack.Local.mk", |part| part["type"] = ty)]
    }),
    ("nested type with a wrong parameter", |draft| {
        // The checkers work with a copy of `Sized Local True.intro`, which hides it.
        let [number, proof] =
            ["Attack.someNumber", "True.intro"].map(|path| id(&constant(draft, path)));
        vec![replace_all(draft, "Attack.Local", number, proof)]
    }),
    ("nested recursor with another name", |draft| {
        let name = json!(draft.add_name("Attack.Rose.other"));
        vec![edit(draft, "Attack.Rose.rec_1", |part| part["name"] = name)]
    }),
    ("nested recursor that hides a field", |draft| {
        vec![edit(draft, "Attack.Rose.rec_1", |part| part["rules"][1]["nfields"] = json!(1))]
    }),
    ("type with a redefined note", |draft| {
        redefine_note(draft);
        vec![at(draft, "Attack.noted")]
    }),
    ("type with a redefined note in its recursor", |draft| {
        redefine_note(draft);
        // `(h : outParam False) → …` instead of `(h : False) → …`.
        let falsum = id(&constant(draft, "False"));
        let note = draft.source.name("outParam").unwrap();
        let note = draft.add(Expr::Const(note, [0].into()));
        let noted = draft.add(Expr::App(note, falsum));
        let rules = recorded(draft, "Attack.Noted.rec", "rules");
        let [ty, rhs] = [&recorded(draft, "Attack.Noted.rec", "type"), &rules[0]["rhs"]]
            .map(|term| json!(draft.replace(id(term), falsum, noted)));
        vec![edit(draft, "Attack.Noted.rec", |part| {
            (part["type"], part["rules"][0]["rhs"]) = (ty, rhs);
        })]
    }),
    ("quotient of an ordinary type", |draft| {
        vec![no_quotient(draft, "Quot"), at(draft, "Quot.lift")]
    }),
    ("quotient with an ordinary constructor", |draft| {
        vec![no_quotient(draft, "Quot.mk"), at(draft, "Quot.ind")]
    }),
    ("computation with an ordinary constructor", |draft| {
        no_quotient(draft, "Quot.ind");
        vec![no_quotient(draft, "Quot.mk"), at(draft, "Attack.liftComputes")]
    }),
    ("computation with an ordinary function", |draft| {
        vec![no_quotient(draft, "Quot.lift"), at(draft, "Attack.liftComputes")]
    }),
    ("quotient with exchanged universes", |draft| {
        vec![edit(draft, "Quot.lift", |part| {
            part["levelParams"].as_array_mut().unwrap().reverse();
        })]
    }),
    ("quotient without a condition", |draft| {
        vec![retype(draft, "Quot.lift", "Attack.liftWithoutProof")]
    }),
    ("quotient with exchanged constants", |draft| {
        let [lift, ind] = ["Quot.lift", "Quot.ind"].map(|path| recorded(draft, path, "kind"));
        edit(draft, "Quot.lift", |part| part["kind"] = ind);
        vec![edit(draft, "Quot.ind", |part| part["kind"] = lift)]
    }),
    ("equality of everything", |draft| {
        let eq = retype(draft, "Eq.refl", "Attack.equalWithoutProof");
        vec![eq, at(draft, "Quot")]
    }),
    ("quotient with another equality", |draft| {
        let names = ["", ".refl", ".rec"].map(|part| {
            let old = draft.source.name(&format!("Attack.Same{part}")).unwrap();
            (old, draft.source.name(&format!("Eq{part}")).unwrap())
        });
        let decl = renamed(draft, "Attack.Same", &names);
        let eq = at(draft, "Eq");
        draft.change(eq, decl);
        vec![eq, at(draft, "Quot")]
    }),
];

/// Attacks that change the text of the export of a constant.
const TEXTS: &[(&str, &str, TextEdit)] = &[
    ("two declarations in one", "Attack.first", |text| {
        let last = text.lines().last().unwrap();
        let mut decl: Value = serde_json::from_str(last).unwrap();
        let mut axiom = decl["thm"].clone();
        axiom["isUnsafe"] = json!(false);
        axiom.as_object_mut().unwrap().retain(|key, _| !["all", "value"].contains(&key.as_str()));
        decl["axiom"] = axiom;
        text.replace(last, &decl.to_string())
    }),
    ("reserved name", "Attack.Rose", |text| {
        text.replace(r#""str":"Attack""#, r#""str":"_nested""#)
    }),
    ("reserved name in a type", "Attack.OverIndex", |text| {
        text.replace(r#""str":"Attack""#, r#""str":"_nested""#)
    }),
    ("reserved name of a type with parameters", "Attack.Left", |text| {
        text.replace(r#""str":"Attack""#, r#""str":"_nested""#)
    }),
    ("only the type of quotients", "Quot", |text| {
        let kept = |line: &&str| {
            !line.contains("inductive")
                && (!line.contains("quot") || line.contains(r#""kind":"type""#))
        };
        text.lines().filter(kept).flat_map(|line| [line, "\n"]).collect()
    }),
];

/// Lets `outParam` give the unit type for everything. Checkers know it by name and
/// leave it out of the types of recursors.
fn redefine_note(draft: &mut Draft<'_>) {
    let value = id(&recorded(draft, "outParam", "value"));
    let value = in_lambdas(draft, value, |draft| {
        let level = id(&recorded(draft, "outParam", "levelParams")[0]);
        let level = draft.add_level(Level::Param(level));
        let unit = draft.source.name("PUnit").unwrap();
        draft.add(Expr::Const(unit, [level].into()))
    });
    edit(draft, "outParam", |part| part["value"] = json!(value));
}

/// Declares another universe parameter for one constant.
fn more_levels(draft: &mut Draft<'_>, path: &str) -> usize {
    let more = json!(draft.add_name("w"));
    edit(draft, path, |part| part["levelParams"].as_array_mut().unwrap().push(more))
}

/// A declaration with other names for some constants.
fn renamed(draft: &mut Draft<'_>, path: &str, names: &[(Id, Id)]) -> Value {
    let mut decl = draft.decl(at(draft, path)).clone();
    for root in roots(&decl) {
        let mut term = id(decl.pointer(&root).unwrap());
        for &(old, new) in names {
            term = rename(draft, term, old, new);
        }
        *decl.pointer_mut(&root).unwrap() = json!(term);
    }
    for &(old, new) in names {
        rename_fields(&mut decl, old, new);
    }
    decl
}

/// Makes an axiom of a constant of quotients, so that it has no special meaning.
fn no_quotient(draft: &mut Draft<'_>, path: &str) -> usize {
    let at = at(draft, path);
    let mut decl = draft.decl(at)["quot"].clone();
    decl["isUnsafe"] = json!(false);
    decl.as_object_mut().unwrap().remove("kind");
    draft.change(at, json!({ "axiom": decl }));
    at
}

/// A definition that uses itself, with this mark, and a theorem that uses it.
fn unchecked(draft: &mut Draft<'_>, safety: &str) -> Vec<usize> {
    let falsum = constant(draft, "False");
    let itself = constant(draft, "Attack.first");
    let mut decl = draft.decl(at(draft, "Attack.first"))["thm"].clone();
    (decl["type"], decl["value"]) = (falsum.clone(), itself.clone());
    (decl["safety"], decl["hints"]) = (json!(safety), json!("opaque"));
    let first = at(draft, "Attack.first");
    draft.change(first, json!({ "def": decl }));
    vec![first, second(draft, |part| (part["type"], part["value"]) = (falsum, itself))]
}

/// An attack: what it does, and the export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attack {
    pub name: String,
    pub export: String,
}

/// Makes all attacks from the export of `tests/fixtures/attacks.lean`. Among them
/// are the correct declarations that the attacks use.
pub fn attacks(source: &Source) -> Vec<Attack> {
    let mut all = Vec::new();
    for (number, decl) in source.decls().iter().enumerate() {
        for part in constants(decl) {
            let name = source.path(id(&part["name"]));
            if name.starts_with("Attack.") && decl.get("inductive").is_none() {
                let export = Draft::new(source).write(&[number]);
                all.push(Attack { name, export });
            }
        }
    }
    for (name, edit) in EDITS {
        let mut draft = Draft::new(source);
        let wanted = edit(&mut draft);
        all.push(Attack { name: (*name).into(), export: draft.write(&wanted) });
    }
    for (name, path, change) in TEXTS {
        let draft = Draft::new(source);
        let export = change(&draft.write(&[at(&draft, path)]));
        all.push(Attack { name: (*name).into(), export });
    }
    all
}
