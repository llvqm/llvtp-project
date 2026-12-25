//! From modules to terms.

use std::collections::HashMap;

use llvtp_ir::{self as ir, Decl, Expr, Module};

use crate::env::{
    Constant, Ctor, Declaration, Environment, Hint, Inductive, Kind, Known, QuotPart, Recursor,
    Rule,
};
use crate::nat::Nat;
use crate::store::{BaseBuilder, Level, LevelNode, Levels, MAX_BOUND, Name, NameNode, Node, Term};

/// Literals with more digits are not worth reading.
pub(crate) const MAX_DIGITS: usize = 1 << 18;
/// The term uses something that does not exist or cannot be judged.
const NEVER: u32 = u32::MAX;

/// Collects modules. Each one must come after those that it imports.
#[derive(Debug)]
pub struct Loader {
    base: BaseBuilder,
    known: Known,
    constants: Vec<Constant>,
    declared_by: Vec<u32>,
    by_name: Vec<u32>,
    declarations: Vec<Declaration>,
    term_limit: usize,
}

/// A module does not fit in the limits of the checker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TooLarge(pub String);

impl std::fmt::Display for TooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for TooLarge {}

/// One module's tables in terms of ours.
struct Tables {
    names: Vec<Name>,
    levels: Vec<Level>,
    terms: Vec<Term>,
    /// For every term, the first declaration that may contain it, because all
    /// constants in it have been declared before.
    since: Vec<u32>,
}

impl Loader {
    /// A loader for modules with at most so many different terms.
    pub fn new(term_limit: usize) -> Self {
        let mut base = BaseBuilder::new();
        let known = Known::new(&mut base);
        Self {
            base,
            known,
            constants: Vec::new(),
            declared_by: Vec::new(),
            by_name: Vec::new(),
            declarations: Vec::new(),
            term_limit: term_limit.min(1 << 31),
        }
    }

    /// Approximate memory in use, in bytes.
    pub fn memory(&self) -> u64 {
        self.base.memory() + (self.constants.len() * 400 + self.declarations.len() * 60) as u64
    }

    pub(crate) fn finish(mut self) -> Environment {
        self.by_name.resize(self.base.names(), 0);
        Environment {
            base: self.base.finish(),
            known: self.known,
            constants: self.constants,
            declared_by: self.declared_by,
            by_name: self.by_name,
            declarations: self.declarations,
        }
    }

    pub fn add(&mut self, module: &Module) -> Result<(), TooLarge> {
        let mut tables = Tables {
            names: Vec::with_capacity(module.names().len()),
            levels: Vec::with_capacity(module.levels().len()),
            terms: Vec::with_capacity(module.exprs().len()),
            since: Vec::with_capacity(module.exprs().len()),
        };
        for name in module.names() {
            let node = match *name {
                ir::Name::Anonymous => NameNode::Anonymous,
                ir::Name::Str(prefix, text) => {
                    let text = self.base.text(module.string(text));
                    NameNode::Str(tables.names[prefix.index()], text)
                }
                ir::Name::Num(prefix, number) => {
                    NameNode::Num(tables.names[prefix.index()], number)
                }
            };
            tables.names.push(self.base.name(node));
        }
        for level in module.levels() {
            let node = match *level {
                ir::Level::Zero => LevelNode::Zero,
                ir::Level::Succ(below) => LevelNode::Succ(tables.levels[below.index()]),
                ir::Level::Max(left, right) => {
                    LevelNode::Max(tables.levels[left.index()], tables.levels[right.index()])
                }
                ir::Level::IMax(left, right) => {
                    LevelNode::IMax(tables.levels[left.index()], tables.levels[right.index()])
                }
                ir::Level::Param(name) => LevelNode::Param(tables.names[name.index()]),
            };
            tables.levels.push(self.base.level(node));
        }

        // Terms are read before the constants of the module are entered, but
        // have to know which declarations those come from.
        let first = self.declarations.len() as u32;
        let own: HashMap<ir::NameId, u32> = (first..)
            .zip(module.decls())
            .flat_map(|(at, decl)| decl.heads().into_iter().map(move |head| (head.name, at)))
            .collect();
        self.by_name.resize(self.base.names(), 0);
        self.terms(module, &own, &mut tables)?;
        for decl in module.decls() {
            let at = self.declarations.len() as u32;
            let declaration = self.declaration(&tables, decl, at);
            self.declarations.push(declaration.unwrap_or_else(|reason| Declaration::Broken {
                name: tables.names[decl.name().index()],
                reason,
            }));
        }
        Ok(())
    }

    fn terms(
        &mut self,
        module: &Module,
        own: &HashMap<ir::NameId, u32>,
        tables: &mut Tables,
    ) -> Result<(), TooLarge> {
        let mut lists: HashMap<ir::LevelsId, Levels> = HashMap::new();
        // The first declaration that may use a constant.
        let usable = |this: &Self, name: ir::NameId, names: &[Name]| match own.get(&name) {
            Some(at) => at + 1,
            None => match this.by_name[names[name.index()].0 as usize].checked_sub(1) {
                Some(constant) => this.declared_by[constant as usize] + 1,
                None => NEVER,
            },
        };
        for expr in module.exprs() {
            let term = |id: ir::ExprId| tables.terms[id.index()];
            let since = |id: ir::ExprId| tables.since[id.index()];
            let (node, since) = match *expr {
                Expr::BVar(index) if index < MAX_BOUND => (Node::Bound(index), 0),
                Expr::BVar(_) => return Err(TooLarge("a variable has too many binders".into())),
                Expr::Sort(level) => (Node::Sort(tables.levels[level.index()]), 0),
                Expr::Const(name, levels) => {
                    let list = *lists.entry(levels).or_insert_with(|| {
                        let list = module.level_list(levels).iter();
                        let list: Vec<_> = list.map(|id| tables.levels[id.index()]).collect();
                        self.base.levels(&list)
                    });
                    let node = Node::Const(tables.names[name.index()], list);
                    (node, usable(self, name, &tables.names))
                }
                Expr::App(function, argument) => (
                    Node::App(term(function), term(argument)),
                    since(function).max(since(argument)),
                ),
                Expr::Lam { ty, body, .. } => {
                    (Node::Lam(term(ty), term(body)), since(ty).max(since(body)))
                }
                Expr::Pi { ty, body, .. } => {
                    (Node::Pi(term(ty), term(body)), since(ty).max(since(body)))
                }
                Expr::Let { ty, value, body, .. } => (
                    Node::Let(term(ty), term(value), term(body)),
                    since(ty).max(since(value)).max(since(body)),
                ),
                Expr::NatLit(digits) => {
                    let digits = module.string(digits);
                    if digits.len() > MAX_DIGITS {
                        return Err(TooLarge("a number has too many digits".into()));
                    }
                    if !ir::is_numeral(digits) {
                        return Err(TooLarge(format!("`{digits}` is not a number")));
                    }
                    let term = self.base.nat(Nat::from_decimal(digits));
                    tables.terms.push(term);
                    tables.since.push(0);
                    continue;
                }
                Expr::StrLit(text) => (Node::Str(self.base.text(module.string(text))), 0),
                Expr::Proj { type_name, index, value } => (
                    Node::Proj(tables.names[type_name.index()], index, term(value)),
                    since(value).max(usable(self, type_name, &tables.names)),
                ),
                // Never reached: a declaration that has one is broken.
                Expr::Ext(_) => (Node::Sort(Level::ZERO), NEVER),
            };
            tables.terms.push(self.base.term(node));
            tables.since.push(since);
            if self.base.terms() > self.term_limit {
                return Err(TooLarge(format!("more than {} terms", self.term_limit)));
            }
        }
        Ok(())
    }

    fn declaration(
        &mut self,
        tables: &Tables,
        decl: &Decl,
        at: u32,
    ) -> Result<Declaration, String> {
        let name = |id: ir::NameId| tables.names[id.index()];
        let names = |ids: &[ir::NameId]| ids.iter().map(|&id| name(id)).collect::<Box<[_]>>();
        // Only constructors and recursors may use constants of their own block.
        let term = |id: ir::ExprId, own: bool| {
            let since = tables.since[id.index()];
            if since > at + u32::from(own) {
                return Err("uses something that is not declared before".to_owned());
            }
            Ok(tables.terms[id.index()])
        };
        let constant = |head: &ir::Head, own: bool, kind: Kind| {
            Ok::<_, String>(Constant {
                name: name(head.name),
                params: names(&head.level_params),
                ty: term(head.ty, own)?,
                kind,
            })
        };
        if decl.is_unsafe() {
            return Err("is unsafe or partial".to_owned());
        }
        let single = match decl {
            Decl::Axiom { head, .. } => constant(head, false, Kind::Axiom)?,
            Decl::Definition { head, value, hints, .. } => {
                let hint = match *hints {
                    ir::Hints::Opaque => Hint::Opaque,
                    ir::Hints::Abbrev => Hint::Abbrev,
                    ir::Hints::Regular(height) => Hint::Regular(height),
                };
                constant(head, false, Kind::Definition { value: term(*value, false)?, hint })?
            }
            Decl::Theorem { head, value, .. } => {
                constant(head, false, Kind::Theorem { value: term(*value, false)? })?
            }
            Decl::Opaque { head, value, .. } => {
                constant(head, false, Kind::Opaque { value: term(*value, false)? })?
            }
            Decl::Quot { head, kind } => {
                let part = match kind {
                    ir::QuotKind::Type => QuotPart::Type,
                    ir::QuotKind::Ctor => QuotPart::Ctor,
                    ir::QuotKind::Lift => QuotPart::Lift,
                    ir::QuotKind::Ind => QuotPart::Ind,
                };
                constant(head, false, Kind::Quot(part))?
            }
            Decl::Ext(_) => return Err("is of an unknown kind".to_owned()),
            Decl::Inductive(block) => {
                let mut types = Vec::new();
                for ty in &block.types {
                    let kind = Kind::Inductive(Inductive {
                        params: ty.num_params,
                        indices: ty.num_indices,
                        nested: ty.num_nested,
                        is_rec: ty.is_rec,
                        is_reflexive: ty.is_reflexive,
                        all: names(&ty.all),
                        ctors: names(&ty.ctors),
                    });
                    types.push(constant(&ty.head, false, kind)?);
                }
                let mut ctors = Vec::new();
                for ctor in &block.ctors {
                    let kind = Kind::Ctor(Ctor {
                        inductive: name(ctor.inductive),
                        index: ctor.index,
                        params: ctor.num_params,
                        fields: ctor.num_fields,
                    });
                    ctors.push(constant(&ctor.head, true, kind)?);
                }
                let mut recursors = Vec::new();
                for recursor in &block.recursors {
                    let mut rules = Vec::new();
                    for rule in &recursor.rules {
                        rules.push(Rule {
                            ctor: name(rule.ctor),
                            fields: rule.num_fields,
                            value: term(rule.rhs, true)?,
                        });
                    }
                    let kind = Kind::Recursor(Recursor {
                        params: recursor.num_params,
                        indices: recursor.num_indices,
                        motives: recursor.num_motives,
                        minors: recursor.num_minors,
                        k: recursor.k,
                        all: names(&recursor.all),
                        rules: rules.into(),
                    });
                    recursors.push(constant(&recursor.head, true, kind)?);
                }
                return Ok(Declaration::Inductive {
                    types: self.enter(types, at)?,
                    ctors: self.enter(ctors, at)?,
                    recursors: self.enter(recursors, at)?,
                });
            }
        };
        Ok(Declaration::Single(self.enter(vec![single], at)?[0]))
    }

    /// Makes constants known under their names.
    fn enter(&mut self, constants: Vec<Constant>, at: u32) -> Result<Box<[u32]>, String> {
        let mut positions = Vec::with_capacity(constants.len());
        for constant in constants {
            let slot = &mut self.by_name[constant.name.0 as usize];
            if *slot != 0 {
                let name = self.base.display(constant.name);
                return Err(format!("declares {name}, which exists already"));
            }
            if !self.base.is_closed(constant.ty) {
                return Err("has a loose variable".to_owned());
            }
            positions.push(self.constants.len() as u32);
            self.constants.push(constant);
            self.declared_by.push(at);
            *slot = self.constants.len() as u32;
        }
        Ok(positions.into())
    }
}
