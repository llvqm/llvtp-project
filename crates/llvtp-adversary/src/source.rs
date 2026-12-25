//! Lean exports that can be changed.
//!
//! This reads and writes exports without any of the code that is tested, so
//! that a wrong file cannot be put right on its way to the checkers.

use std::collections::{HashMap, HashSet};
use std::fmt::Write;

use serde_json::{Value, json};

pub type Id = usize;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Name {
    Anonymous,
    Str(Id, Box<str>),
    Num(Id, u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(Id),
    Max(Id, Id),
    IMax(Id, Id),
    Param(Id),
}

/// Name and kind of a variable.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Binder {
    pub name: Id,
    pub info: Box<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Var(usize),
    Sort(Id),
    Const(Id, Box<[Id]>),
    App(Id, Id),
    Lam(Binder, Id, Id),
    Pi(Binder, Id, Id),
    /// Type, value and body.
    Let(Id, bool, Id, Id, Id),
    Nat(Box<str>),
    Text(Box<str>),
    Proj(Id, u64, Id),
}

impl Expr {
    pub fn children(&self) -> Vec<Id> {
        match *self {
            Self::App(a, b) | Self::Lam(_, a, b) | Self::Pi(_, a, b) => vec![a, b],
            Self::Let(_, _, a, b, c) => vec![a, b, c],
            Self::Proj(_, _, a) => vec![a],
            _ => vec![],
        }
    }

    /// How many more variables a child can use than the term itself.
    pub fn binds(&self, child: usize) -> usize {
        match self {
            Self::Lam(..) | Self::Pi(..) => usize::from(child == 1),
            Self::Let(..) => usize::from(child == 2),
            _ => 0,
        }
    }

    pub fn with_children(&self, new: &[Id]) -> Self {
        match self {
            Self::App(..) => Self::App(new[0], new[1]),
            Self::Lam(binder, ..) => Self::Lam(binder.clone(), new[0], new[1]),
            Self::Pi(binder, ..) => Self::Pi(binder.clone(), new[0], new[1]),
            Self::Let(name, nondep, ..) => Self::Let(*name, *nondep, new[0], new[1], new[2]),
            Self::Proj(name, index, _) => Self::Proj(*name, *index, new[0]),
            _ => self.clone(),
        }
    }
}

/// Where a declaration has terms: JSON pointers to their numbers.
pub fn roots(decl: &Value) -> Vec<String> {
    let (kind, body) = parts(decl);
    let mut roots = Vec::new();
    if kind != "inductive" {
        roots.push(format!("/{kind}/type"));
        if body.get("value").is_some() {
            roots.push(format!("/{kind}/value"));
        }
        return roots;
    }
    for group in ["types", "ctors", "recs"] {
        for (at, part) in list(&body[group]).iter().enumerate() {
            roots.push(format!("/inductive/{group}/{at}/type"));
            for rule in 0..part.get("rules").map_or(0, |rules| list(rules).len()) {
                roots.push(format!("/inductive/{group}/{at}/rules/{rule}/rhs"));
            }
        }
    }
    roots
}

/// The constants that a declaration introduces, as objects with a name, a type
/// and universe parameters.
pub fn constants(decl: &Value) -> Vec<&Value> {
    let (kind, body) = parts(decl);
    if kind != "inductive" {
        return vec![body];
    }
    ["types", "ctors", "recs"].iter().flat_map(|group| list(&body[group])).collect()
}

pub fn parts(decl: &Value) -> (&str, &Value) {
    let (kind, body) = decl.as_object().and_then(|object| object.iter().next()).expect("an object");
    (kind, body)
}

pub fn list(value: &Value) -> &[Value] {
    value.as_array().map_or(&[], Vec::as_slice)
}

pub fn id(value: &Value) -> Id {
    value.as_u64().expect("a number") as usize
}

#[derive(Debug, Default)]
struct Terms {
    names: Vec<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
    /// For every term, how many variables it needs from outside.
    loose: Vec<usize>,
    known_names: HashMap<Name, Id>,
    known_levels: HashMap<Level, Id>,
    known_exprs: HashMap<Expr, Id>,
}

/// A correct export.
#[derive(Debug)]
pub struct Source {
    meta: String,
    terms: Terms,
    decls: Vec<Value>,
    /// The declaration of every constant, by the constant's name.
    by_name: HashMap<Id, usize>,
    paths: HashMap<String, Id>,
    /// Constants with the same type and the same number of universe parameters.
    alike: HashMap<(Id, usize), Vec<Id>>,
}

impl Source {
    /// Reads an export that Lean's exporter wrote.
    ///
    /// # Panics
    ///
    /// If it is not one. This is for files that are known to be good.
    pub fn new(text: &str) -> Self {
        let mut lines = text.lines();
        let mut source = Self {
            meta: lines.next().expect("a first line").to_owned(),
            terms: Terms::default(),
            decls: Vec::new(),
            by_name: HashMap::new(),
            paths: HashMap::from([(String::new(), 0)]),
            alike: HashMap::new(),
        };
        source.terms.names.push(Name::Anonymous);
        source.terms.levels.push(Level::Zero);
        source.terms.known_levels.insert(Level::Zero, 0);
        for line in lines {
            source.record(serde_json::from_str(line).expect("JSON"));
        }
        for (at, decl) in source.decls.iter().enumerate() {
            for constant in constants(decl) {
                let (name, params) = (id(&constant["name"]), list(&constant["levelParams"]).len());
                source.by_name.insert(name, at);
                source.alike.entry((id(&constant["type"]), params)).or_default().push(name);
            }
        }
        for (at, name) in source.terms.names.iter().enumerate().skip(1) {
            let (prefix, last) = match name {
                Name::Str(prefix, text) => (*prefix, text.to_string()),
                Name::Num(prefix, number) => (*prefix, number.to_string()),
                Name::Anonymous => continue,
            };
            let mut path = source.path(prefix);
            if !path.is_empty() {
                path.push('.');
            }
            source.paths.insert(path + &last, at);
        }
        source
    }

    fn record(&mut self, record: Value) {
        let two = |value: &Value| (id(&value[0]), id(&value[1]));
        let text = |value: &Value| value.as_str().expect("a string").into();
        if let Some(number) = record.get("in") {
            let name = match (&record["str"], &record["num"]) {
                (Value::Null, num) => {
                    Name::Num(id(&num["pre"]), num["i"].as_u64().expect("a number"))
                }
                (part, _) => Name::Str(id(&part["pre"]), text(&part["str"])),
            };
            assert_eq!(id(number), self.terms.names.len());
            self.terms.known_names.insert(name.clone(), self.terms.names.len());
            self.terms.names.push(name);
        } else if let Some(number) = record.get("il") {
            let (kind, value) = other(&record, "il");
            let level = match kind {
                "succ" => Level::Succ(id(value)),
                "param" => Level::Param(id(value)),
                "max" => Level::Max(two(value).0, two(value).1),
                "imax" => Level::IMax(two(value).0, two(value).1),
                _ => panic!("unknown level {kind}"),
            };
            assert_eq!(id(number), self.terms.levels.len());
            self.terms.known_levels.insert(level, self.terms.levels.len());
            self.terms.levels.push(level);
        } else if let Some(number) = record.get("ie") {
            let (kind, value) = other(&record, "ie");
            let binder = || Binder { name: id(&value["name"]), info: text(&value["binderInfo"]) };
            let part = |key: &str| id(&value[key]);
            let expr = match kind {
                "bvar" => Expr::Var(id(value)),
                "sort" => Expr::Sort(id(value)),
                "const" => {
                    let levels = list(&value["us"]).iter().map(id).collect();
                    Expr::Const(part("name"), levels)
                }
                "app" => Expr::App(part("fn"), part("arg")),
                "lam" => Expr::Lam(binder(), part("type"), part("body")),
                "forallE" => Expr::Pi(binder(), part("type"), part("body")),
                "letE" => {
                    let nondep = value["nondep"].as_bool().expect("a truth value");
                    Expr::Let(part("name"), nondep, part("type"), part("value"), part("body"))
                }
                "natVal" => Expr::Nat(text(value)),
                "strVal" => Expr::Text(text(value)),
                "proj" => {
                    let index = value["idx"].as_u64().expect("a number");
                    Expr::Proj(part("typeName"), index, part("struct"))
                }
                _ => panic!("unknown term {kind}"),
            };
            assert_eq!(id(number), self.terms.exprs.len());
            let loose = loose(&expr, |id| self.terms.loose[id]);
            self.terms.loose.push(loose);
            self.terms.known_exprs.insert(expr.clone(), self.terms.exprs.len());
            self.terms.exprs.push(expr);
        } else {
            self.decls.push(record);
        }
    }

    pub fn decls(&self) -> &[Value] {
        &self.decls
    }

    /// The name with this path, such as `Nat.add`.
    pub fn name(&self, path: &str) -> Option<Id> {
        self.paths.get(path).copied()
    }

    pub fn path(&self, name: Id) -> String {
        let (prefix, last) = match &self.terms.names[name] {
            Name::Anonymous => return String::new(),
            Name::Str(prefix, text) => (*prefix, text.to_string()),
            Name::Num(prefix, number) => (*prefix, number.to_string()),
        };
        let prefix = self.path(prefix);
        if prefix.is_empty() { last } else { format!("{prefix}.{last}") }
    }

    /// The declaration that introduces a constant.
    pub fn declaring(&self, name: Id) -> Option<usize> {
        self.by_name.get(&name).copied()
    }

    /// Constants that have the type of this one.
    pub fn alike(&self, name: Id) -> &[Id] {
        let Some(at) = self.declaring(name) else { return &[] };
        let constants = constants(&self.decls[at]);
        let own = constants.iter().find(|constant| id(&constant["name"]) == name);
        let own = own.expect("the declaration introduces it");
        let key = (id(&own["type"]), list(&own["levelParams"]).len());
        &self.alike[&key]
    }
}

fn other<'a>(record: &'a Value, number: &str) -> (&'a str, &'a Value) {
    let mut entries = record.as_object().expect("an object").iter();
    let (kind, value) = entries.find(|(key, _)| *key != number).expect("a kind");
    (kind, value)
}

fn loose(expr: &Expr, of: impl Fn(Id) -> usize) -> usize {
    if let Expr::Var(index) = expr {
        return index + 1;
    }
    let children = expr.children();
    let counts = children.iter().enumerate();
    counts.map(|(at, child)| of(*child).saturating_sub(expr.binds(at))).max().unwrap_or(0)
}

/// An export with changes. Numbers of names, levels, terms and declarations are
/// those of the source, followed by new ones.
#[derive(Debug)]
pub struct Draft<'a> {
    pub source: &'a Source,
    new: Terms,
    changed: HashMap<usize, Value>,
    added: Vec<Value>,
}

impl<'a> Draft<'a> {
    pub fn new(source: &'a Source) -> Self {
        Self { source, new: Terms::default(), changed: HashMap::new(), added: Vec::new() }
    }

    pub fn expr(&self, id: Id) -> &Expr {
        let old = &self.source.terms.exprs;
        old.get(id).unwrap_or_else(|| &self.new.exprs[id - old.len()])
    }

    pub fn level(&self, id: Id) -> Level {
        let old = &self.source.terms.levels;
        old.get(id).copied().unwrap_or_else(|| self.new.levels[id - old.len()])
    }

    fn name(&self, id: Id) -> &Name {
        let old = &self.source.terms.names;
        old.get(id).unwrap_or_else(|| &self.new.names[id - old.len()])
    }

    /// How many variables a term needs from outside.
    pub fn loose(&self, id: Id) -> usize {
        let old = &self.source.terms.loose;
        old.get(id).copied().unwrap_or_else(|| self.new.loose[id - old.len()])
    }

    pub fn add(&mut self, expr: Expr) -> Id {
        let known = self.source.terms.known_exprs.get(&expr);
        if let Some(id) = known.or_else(|| self.new.known_exprs.get(&expr)) {
            return *id;
        }
        let id = self.source.terms.exprs.len() + self.new.exprs.len();
        let loose = loose(&expr, |id| self.loose(id));
        self.new.loose.push(loose);
        self.new.known_exprs.insert(expr.clone(), id);
        self.new.exprs.push(expr);
        id
    }

    pub fn add_level(&mut self, level: Level) -> Id {
        let known = self.source.terms.known_levels.get(&level);
        if let Some(id) = known.or_else(|| self.new.known_levels.get(&level)) {
            return *id;
        }
        let id = self.source.terms.levels.len() + self.new.levels.len();
        self.new.known_levels.insert(level, id);
        self.new.levels.push(level);
        id
    }

    /// A name such as `Nat.add`, which may be new.
    pub fn add_name(&mut self, path: &str) -> Id {
        path.split('.').fold(0, |prefix, part| {
            let name = Name::Str(prefix, part.into());
            let known = self.source.terms.known_names.get(&name);
            if let Some(id) = known.or_else(|| self.new.known_names.get(&name)) {
                return *id;
            }
            let id = self.source.terms.names.len() + self.new.names.len();
            self.new.known_names.insert(name.clone(), id);
            self.new.names.push(name);
            id
        })
    }

    pub fn decl(&self, at: usize) -> &Value {
        let old = &self.source.decls;
        let changed = self.changed.get(&at);
        changed.or_else(|| old.get(at)).unwrap_or_else(|| &self.added[at - old.len()])
    }

    /// Puts another declaration in the place of one.
    pub fn change(&mut self, at: usize, decl: Value) {
        self.changed.insert(at, decl);
    }

    pub fn add_decl(&mut self, decl: Value) -> usize {
        self.added.push(decl);
        self.source.decls.len() + self.added.len() - 1
    }

    /// Adds a theorem without universe parameters.
    pub fn theorem(&mut self, name: &str, ty: Id, value: Id) -> usize {
        let name = self.add_name(name);
        self.add_decl(json!({"thm":
            {"all": [name], "levelParams": [], "name": name, "type": ty, "value": value}}))
    }

    /// All terms that a term consists of.
    pub fn subterms(&self, roots: &[Id]) -> Vec<Id> {
        let (mut seen, mut found, mut stack) = (HashSet::new(), Vec::new(), roots.to_vec());
        while let Some(id) = stack.pop() {
            if seen.insert(id) {
                found.push(id);
                stack.extend(self.expr(id).children());
            }
        }
        found.sort_unstable();
        found
    }

    /// Replaces a term without loose variables wherever it occurs.
    pub fn replace(&mut self, root: Id, from: Id, to: Id) -> Id {
        self.replace_with(root, from, to, &mut HashMap::new())
    }

    fn replace_with(&mut self, root: Id, from: Id, to: Id, done: &mut HashMap<Id, Id>) -> Id {
        if root == from {
            return to;
        }
        if let Some(new) = done.get(&root) {
            return *new;
        }
        let expr = self.expr(root).clone();
        let old = expr.children();
        let new: Vec<Id> =
            old.iter().map(|child| self.replace_with(*child, from, to, done)).collect();
        let result = if old == new { root } else { self.add(expr.with_children(&new)) };
        done.insert(root, result);
        result
    }

    /// Writes some declarations and all that they use as an export.
    pub fn write(&self, wanted: &[usize]) -> String {
        let mut writer = Writer {
            draft: self,
            out: self.source.meta.clone() + "\n",
            names: HashMap::from([(0, 0)]),
            levels: HashMap::from([(0, 0)]),
            exprs: HashMap::new(),
            decls: HashSet::new(),
            by_name: self.source.by_name.clone(),
        };
        for (at, decl) in self.added.iter().enumerate() {
            for constant in constants(decl) {
                writer.by_name.insert(id(&constant["name"]), self.source.decls.len() + at);
            }
        }
        for at in wanted {
            writer.decl(*at);
        }
        writer.out
    }
}

struct Writer<'a> {
    draft: &'a Draft<'a>,
    out: String,
    names: HashMap<Id, usize>,
    levels: HashMap<Id, usize>,
    exprs: HashMap<Id, usize>,
    decls: HashSet<usize>,
    by_name: HashMap<Id, usize>,
}

impl Writer<'_> {
    fn declares(&self, path: &str, at: usize) -> bool {
        let name = self.draft.source.name(path);
        name.is_some_and(|name| self.by_name.get(&name) == Some(&at))
    }

    fn named(&mut self, path: &str) {
        let name = self.draft.source.name(path);
        if let Some(at) = name.and_then(|name| self.by_name.get(&name).copied()) {
            self.decl(at);
        }
    }

    /// Writes a declaration after all that it uses. If it uses itself in a
    /// circle, the file is wrong, as it should be.
    fn decl(&mut self, at: usize) {
        if self.decls.contains(&at) {
            return;
        }
        // `Quot` brings the other quotient constants with it.
        if ["Quot.mk", "Quot.lift", "Quot.ind"].iter().any(|path| self.declares(path, at)) {
            self.named("Quot");
        }
        if !self.decls.insert(at) {
            return;
        }
        let decl = self.draft.decl(at).clone();
        let roots: Vec<Id> =
            roots(&decl).iter().map(|root| id(decl.pointer(root).expect("a root"))).collect();
        for expr in self.draft.subterms(&roots) {
            let name = match self.draft.expr(expr) {
                Expr::Const(name, _) | Expr::Proj(name, ..) => *name,
                Expr::Nat(_) => {
                    self.named("Nat");
                    continue;
                }
                Expr::Text(_) => {
                    for path in ["String", "String.ofList", "Char.ofNat"] {
                        self.named(path);
                    }
                    continue;
                }
                _ => continue,
            };
            if let Some(at) = self.by_name.get(&name).copied() {
                self.decl(at);
            }
        }
        let quotient = parts(&decl).0 == "quot";
        if quotient {
            self.named("Eq");
        }
        let decl = self.renumbered(&decl, "");
        let _ = writeln!(self.out, "{decl}");
        // One of the quotient constants needs all of them.
        if quotient {
            for path in ["Quot.mk", "Quot.lift", "Quot.ind"] {
                self.named(path);
            }
        }
    }

    fn renumbered(&mut self, value: &Value, key: &str) -> Value {
        match value {
            Value::Object(entries) => {
                let entries = entries.iter();
                entries.map(|(key, value)| (key.clone(), self.renumbered(value, key))).collect()
            }
            Value::Array(items) => {
                items.iter().map(|item| self.renumbered(item, key)).collect::<Vec<_>>().into()
            }
            Value::Number(_) => match key {
                "name" | "induct" | "ctor" | "all" | "levelParams" | "ctors" => {
                    self.name(id(value)).into()
                }
                "type" | "value" | "rhs" => self.expr(id(value)).into(),
                _ => value.clone(),
            },
            _ => value.clone(),
        }
    }

    fn name(&mut self, old: Id) -> usize {
        if let Some(new) = self.names.get(&old) {
            return *new;
        }
        let record = match self.draft.name(old).clone() {
            Name::Anonymous => return 0,
            Name::Str(prefix, text) => json!({"str": {"pre": self.name(prefix), "str": text}}),
            Name::Num(prefix, number) => json!({"num": {"pre": self.name(prefix), "i": number}}),
        };
        let new = self.names.len();
        self.names.insert(old, new);
        self.line(record, "in", new)
    }

    fn line(&mut self, mut record: Value, key: &str, number: usize) -> usize {
        record[key] = number.into();
        let _ = writeln!(self.out, "{record}");
        number
    }

    fn level(&mut self, old: Id) -> usize {
        if let Some(new) = self.levels.get(&old) {
            return *new;
        }
        let record = match self.draft.level(old) {
            Level::Zero => return 0,
            Level::Succ(level) => json!({"succ": self.level(level)}),
            Level::Max(a, b) => json!({"max": [self.level(a), self.level(b)]}),
            Level::IMax(a, b) => json!({"imax": [self.level(a), self.level(b)]}),
            Level::Param(name) => json!({"param": self.name(name)}),
        };
        let new = self.levels.len();
        self.levels.insert(old, new);
        self.line(record, "il", new)
    }

    fn expr(&mut self, old: Id) -> usize {
        if let Some(new) = self.exprs.get(&old) {
            return *new;
        }
        let expr = self.draft.expr(old).clone();
        let record = match expr {
            Expr::Var(index) => json!({"bvar": index}),
            Expr::Sort(level) => json!({"sort": self.level(level)}),
            Expr::Const(name, levels) => {
                let levels: Vec<usize> = levels.iter().map(|level| self.level(*level)).collect();
                json!({"const": {"name": self.name(name), "us": levels}})
            }
            Expr::App(f, x) => json!({"app": {"fn": self.expr(f), "arg": self.expr(x)}}),
            Expr::Lam(binder, ty, body) => json!({"lam": self.binder(&binder, ty, body)}),
            Expr::Pi(binder, ty, body) => json!({"forallE": self.binder(&binder, ty, body)}),
            Expr::Let(name, nondep, ty, value, body) => json!({"letE": {
                "name": self.name(name), "nondep": nondep, "type": self.expr(ty),
                "value": self.expr(value), "body": self.expr(body)}}),
            Expr::Nat(digits) => json!({"natVal": digits}),
            Expr::Text(text) => json!({"strVal": text}),
            Expr::Proj(name, index, value) => json!({"proj":
                {"typeName": self.name(name), "idx": index, "struct": self.expr(value)}}),
        };
        let new = self.exprs.len();
        self.exprs.insert(old, new);
        self.line(record, "ie", new)
    }

    fn binder(&mut self, binder: &Binder, ty: Id, body: Id) -> Value {
        json!({"name": self.name(binder.name), "binderInfo": binder.info,
            "type": self.expr(ty), "body": self.expr(body)})
    }
}
