//! Questions about single terms.

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::AtomicU32;
use std::time::Instant;

use llvtp_ir::{self as ir, BinderInfo, ClosedTerm, Expr, IrError, Limits, ModuleBuilder};

use crate::control::{Control, Meter, Result, Stop, limit, reject};
use crate::infer::{Checker, Rules};
use crate::load::MAX_DIGITS;
use crate::nat::Nat;
use crate::run::{Options, Program};
use crate::store::{Level, LevelNode, Levels, MAX_BOUND, Name, NameNode, Node, Store, Term};

/// Why a question was not answered with yes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Problem {
    /// The answer is no.
    Wrong(String),
    /// Nothing is known, because something ran out.
    Unfinished(String),
}

/// These take the modules for granted: they are worth as much as an earlier
/// [`check`](Program::check). Terms may mention universe parameters without
/// declaring them. In both terms of a question, the same name is the same
/// parameter.
impl Program {
    /// Checks a term and returns its type, one of several that are equal by
    /// definition. Names of bound variables are lost.
    pub fn type_of(
        &self,
        term: &ClosedTerm,
        options: &Options,
    ) -> std::result::Result<ClosedTerm, Problem> {
        self.ask([term], options, |checker, [found]| {
            let (_, ty) = found;
            checker.write(ty, term.tables().meta().clone())
        })
    }

    /// Whether a statement is a proposition and a term proves it.
    pub fn proves(
        &self,
        proof: &ClosedTerm,
        statement: &ClosedTerm,
        options: &Options,
    ) -> std::result::Result<(), Problem> {
        self.ask([statement, proof], options, |checker, [(statement, sort), (_, proved)]| {
            let level = checker.expect_sort(sort)?;
            if !checker.store.is_always_zero(level)? {
                return reject("the statement is not a proposition");
            }
            if checker.equal(proved, statement)? {
                Ok(())
            } else {
                reject("the proof does not prove the statement")
            }
        })
    }

    /// Whether two terms have the same type and are equal by definition.
    pub fn are_equal(
        &self,
        left: &ClosedTerm,
        right: &ClosedTerm,
        options: &Options,
    ) -> std::result::Result<(), Problem> {
        self.ask([left, right], options, |checker, [(left, left_type), (right, right_type)]| {
            if !checker.equal(left_type, right_type)? {
                return reject("the terms have different types");
            }
            if checker.equal(left, right)? { Ok(()) } else { reject("the terms are not equal") }
        })
    }

    /// Checks some terms and hands them on with their types.
    fn ask<T: Send, const N: usize>(
        &self,
        terms: [&ClosedTerm; N],
        options: &Options,
        answer: impl FnOnce(&mut Checker<'_>, [(Term, Term); N]) -> Result<T> + Send,
    ) -> std::result::Result<T, Problem> {
        let Some(rules) = Rules::of_revision(options.revision) else {
            let reason = format!("the rules of revision {} are not known", options.revision);
            return Err(Problem::Unfinished(reason));
        };
        let control = Control {
            deadline: options.timeout.and_then(|timeout| Instant::now().checked_add(timeout)),
            end: AtomicU32::new(u32::MAX),
        };
        let work = || {
            control.look_at_clock()?;
            let meter = Meter::new(&control, options.stack);
            let store = Store::new(&self.env.base, meter, options.terms);
            let mut checker = Checker::new(&self.env, rules, store);
            // Every constant comes before the question.
            checker.start(self.env.declarations.len() as u32);
            let mut params = Vec::new();
            let mut found = [(Term(0), Term(0)); N];
            for (place, term) in found.iter_mut().zip(terms) {
                place.0 = checker.read(term, &mut params)?;
            }
            params.sort_unstable();
            params.dedup();
            let params: Arc<[Name]> = params.into();
            for (term, ty) in &mut found {
                *ty = checker.check(*term, &params)?;
            }
            answer(&mut checker, found)
        };
        let result = std::thread::scope(|scope| {
            let builder = std::thread::Builder::new().stack_size(options.stack);
            match builder.spawn_scoped(scope, work) {
                Ok(thread) => thread.join().unwrap_or_else(|_| limit("the checker has an error")),
                Err(error) => limit(error.to_string()),
            }
        });
        control.look_at_clock().and(result).map_err(|stop| match *stop {
            Stop::Rejected(reason) => Problem::Wrong(reason),
            Stop::Limit(reason) => Problem::Unfinished(reason),
            Stop::Cancelled => unreachable!("nobody cancels it"),
        })
    }
}

impl Checker<'_> {
    /// Takes in a term, and adds its universe parameters to `params`.
    fn read(&mut self, term: &ClosedTerm, params: &mut Vec<Name>) -> Result<Term> {
        let (tables, store) = (term.tables(), &mut self.store);
        let mut names: Vec<Name> = Vec::with_capacity(tables.names().len());
        for name in tables.names() {
            let node = match *name {
                ir::Name::Anonymous => NameNode::Anonymous,
                ir::Name::Str(prefix, text) => {
                    NameNode::Str(names[prefix.index()], store.text(tables.string(text)))
                }
                ir::Name::Num(prefix, number) => NameNode::Num(names[prefix.index()], number),
            };
            names.push(store.name(node));
        }
        params.extend(term.level_params().iter().map(|name| names[name.index()]));
        let mut levels: Vec<Level> = Vec::with_capacity(tables.levels().len());
        for level in tables.levels() {
            let at = |id: ir::LevelId| levels[id.index()];
            let node = match *level {
                ir::Level::Zero => LevelNode::Zero,
                ir::Level::Succ(below) => LevelNode::Succ(at(below)),
                ir::Level::Max(left, right) => LevelNode::Max(at(left), at(right)),
                ir::Level::IMax(left, right) => LevelNode::IMax(at(left), at(right)),
                ir::Level::Param(name) => LevelNode::Param(names[name.index()]),
            };
            levels.push(store.level(node));
        }
        let mut lists: HashMap<ir::LevelsId, Levels> = HashMap::new();
        let mut terms: Vec<Term> = Vec::with_capacity(tables.exprs().len());
        for expr in tables.exprs() {
            store.step()?;
            let at = |id: ir::ExprId| terms[id.index()];
            let node = match *expr {
                Expr::BVar(index) if index < MAX_BOUND => Node::Bound(index),
                Expr::BVar(_) => return limit("a variable has too many binders"),
                Expr::Sort(level) => Node::Sort(levels[level.index()]),
                Expr::Const(name, list) => {
                    let list = *lists.entry(list).or_insert_with(|| {
                        let list = tables.level_list(list).iter();
                        store.levels(list.map(|level| levels[level.index()]).collect())
                    });
                    Node::Const(names[name.index()], list)
                }
                Expr::App(function, argument) => Node::App(at(function), at(argument)),
                Expr::Lam { ty, body, .. } => Node::Lam(at(ty), at(body)),
                Expr::Pi { ty, body, .. } => Node::Pi(at(ty), at(body)),
                Expr::Let { ty, value, body, .. } => Node::Let(at(ty), at(value), at(body)),
                Expr::NatLit(digits) => {
                    let digits = tables.string(digits);
                    if digits.len() > MAX_DIGITS {
                        return limit("a number has too many digits");
                    }
                    let number = Nat::from_decimal(digits);
                    store.charge(number.limbs().saturating_mul(number.limbs()))?;
                    terms.push(store.nat(number));
                    continue;
                }
                Expr::StrLit(text) => Node::Str(store.text(tables.string(text))),
                Expr::Proj { type_name, index, value } => {
                    Node::Proj(names[type_name.index()], index, at(value))
                }
                Expr::Ext(_) => return reject("the theory has no such terms"),
            };
            terms.push(store.term(node));
        }
        Ok(terms[term.root().index()])
    }

    /// Writes down a term that has neither free variables nor names of its own
    /// making.
    fn write(&mut self, term: Term, meta: ir::Meta) -> Result<ClosedTerm> {
        let mut writer = Writer {
            builder: ModuleBuilder::new(Limits::default()),
            names: HashMap::from([(Name::ANONYMOUS, ir::NameId::ANONYMOUS)]),
            levels: HashMap::from([(Level::ZERO, ir::LevelId::ZERO)]),
        };
        let mut done: HashMap<Term, ir::ExprId> = HashMap::new();
        let mut stack = vec![term];
        while let Some(&current) = stack.last() {
            self.store.step()?;
            if done.contains_key(&current) {
                stack.pop();
                continue;
            }
            let node = self.store.node(current);
            let parts: &[Term] = match &node {
                Node::App(left, right) | Node::Lam(left, right) | Node::Pi(left, right) => {
                    &[*left, *right]
                }
                Node::Let(ty, value, body) => &[*ty, *value, *body],
                Node::Proj(_, _, value) => &[*value],
                _ => &[],
            };
            let before = stack.len();
            stack.extend(parts.iter().rev().filter(|part| !done.contains_key(part)));
            if stack.len() > before {
                continue;
            }
            let written = writer.node(&mut self.store, node, &done)?;
            done.insert(current, written);
        }
        written(writer.builder.finish_term(meta, done[&term]))
    }
}

fn written<T>(result: std::result::Result<T, IrError>) -> Result<T> {
    result.or_else(|error| limit(error.to_string()))
}

/// Translates terms back into the IR.
struct Writer {
    builder: ModuleBuilder,
    names: HashMap<Name, ir::NameId>,
    levels: HashMap<Level, ir::LevelId>,
}

impl Writer {
    fn name(&mut self, store: &mut Store<'_>, name: Name) -> Result<ir::NameId> {
        // The parts that have not been written, last one first.
        let (mut parts, mut rest) = (Vec::new(), name);
        let mut prefix = loop {
            store.step()?;
            if let Some(&id) = self.names.get(&rest) {
                break id;
            }
            parts.push(rest);
            rest = match store.name_node(rest) {
                NameNode::Str(prefix, _) | NameNode::Num(prefix, _) => prefix,
                NameNode::Anonymous => unreachable!("it is known from the start"),
                NameNode::Fresh(_) => unreachable!("only while an inductive type is checked"),
            };
        };
        for name in parts.into_iter().rev() {
            let node = match store.name_node(name) {
                NameNode::Num(_, number) => ir::Name::Num(prefix, number),
                NameNode::Str(_, text) => {
                    ir::Name::Str(prefix, written(self.builder.string(store.text_str(text)))?)
                }
                NameNode::Anonymous | NameNode::Fresh(_) => unreachable!("stopped above"),
            };
            prefix = written(self.builder.name(node))?;
            self.names.insert(name, prefix);
        }
        Ok(prefix)
    }

    fn level(&mut self, store: &mut Store<'_>, level: Level) -> Result<ir::LevelId> {
        let mut stack = vec![level];
        while let Some(&current) = stack.last() {
            store.step()?;
            if self.levels.contains_key(&current) {
                stack.pop();
                continue;
            }
            let node = store.level_node(current);
            let parts: &[Level] = match &node {
                LevelNode::Zero | LevelNode::Param(_) => &[],
                LevelNode::Succ(below) => &[*below],
                LevelNode::Max(left, right) | LevelNode::IMax(left, right) => &[*left, *right],
            };
            let before = stack.len();
            stack.extend(parts.iter().filter(|part| !self.levels.contains_key(part)));
            if stack.len() > before {
                continue;
            }
            let at = |level: Level| self.levels[&level];
            let node = match node {
                LevelNode::Zero => ir::Level::Zero,
                LevelNode::Succ(below) => ir::Level::Succ(at(below)),
                LevelNode::Max(left, right) => ir::Level::Max(at(left), at(right)),
                LevelNode::IMax(left, right) => ir::Level::IMax(at(left), at(right)),
                LevelNode::Param(name) => ir::Level::Param(self.name(store, name)?),
            };
            let id = written(self.builder.level(node))?;
            self.levels.insert(current, id);
        }
        Ok(self.levels[&level])
    }

    /// Writes a node whose parts have been written.
    fn node(
        &mut self,
        store: &mut Store<'_>,
        node: Node,
        done: &HashMap<Term, ir::ExprId>,
    ) -> Result<ir::ExprId> {
        let at = |term: Term| done[&term];
        let (name, info) = (ir::NameId::ANONYMOUS, BinderInfo::Default);
        let expr = match node {
            Node::Bound(index) => Expr::BVar(index),
            Node::Free(_) => unreachable!("the term is closed"),
            Node::Sort(level) => Expr::Sort(self.level(store, level)?),
            Node::Const(name, levels) => {
                let list: Vec<ir::LevelId> = (store.list(levels).clone().iter())
                    .map(|&level| self.level(store, level))
                    .collect::<Result<_>>()?;
                Expr::Const(self.name(store, name)?, written(self.builder.levels(&list))?)
            }
            Node::App(function, argument) => Expr::App(at(function), at(argument)),
            Node::Lam(ty, body) => Expr::Lam { name, info, ty: at(ty), body: at(body) },
            Node::Pi(ty, body) => Expr::Pi { name, info, ty: at(ty), body: at(body) },
            Node::Let(ty, value, body) => {
                Expr::Let { name, nondep: false, ty: at(ty), value: at(value), body: at(body) }
            }
            Node::Nat(value) => Expr::NatLit(written(self.builder.string(&value.to_string()))?),
            Node::BigNat(id) => Expr::NatLit(written(self.builder.string(&store.digits(id)?))?),
            Node::Str(text) => Expr::StrLit(written(self.builder.string(store.text_str(text)))?),
            Node::Proj(name, index, value) => {
                Expr::Proj { type_name: self.name(store, name)?, index, value: at(value) }
            }
        };
        written(self.builder.expr(expr))
    }
}
