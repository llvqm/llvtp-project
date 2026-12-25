//! Inductive types that contain themselves inside another inductive type, such
//! as trees with a list of subtrees.
//!
//! The other type is copied into the block with its parameters filled in, so
//! that an ordinary block of types results. What follows from that is then
//! translated back.

use std::collections::HashMap;

use crate::control::{Result, reject};
use crate::env::{Constant, Kind};
use crate::inductive::{Block, BlockType, Mentions};
use crate::infer::Checker;
use crate::store::{Name, Node, Term};

/// A block together with the copies that it needs.
#[derive(Debug)]
pub(crate) struct Expansion {
    pub block: Block,
    /// Variables for the parameters of the block.
    params: Vec<Term>,
    /// For every copy, the type with its parameters filled in, which may
    /// contain the variables above, and the name of the copy.
    pub nested: Vec<(Term, Name)>,
    /// For every constructor of a copy, the position of the copy and the
    /// original.
    ctors: HashMap<Name, (usize, Name)>,
    /// Number of types without the copies.
    original: usize,
}

impl Expansion {
    pub fn new(checker: &mut Checker<'_>, block: &Block, mentions: &mut Mentions) -> Result<Self> {
        let mut this = Self {
            block: block.clone(),
            params: Vec::new(),
            nested: Vec::new(),
            ctors: HashMap::new(),
            original: block.types.len(),
        };
        let (params, _) = open_params(checker, block.types[0].ty, block.params)?;
        this.params = params;
        let mut at = 0;
        while at < this.block.types.len() {
            for ctor in 0..this.block.types[at].ctors.len() {
                let ty = this.block.types[at].ctors[ctor].1;
                // Every constructor has variables of its own, because their
                // types may be written differently.
                let (own, body) = open_params(checker, ty, block.params)?;
                if !mentions.any(checker, body)? {
                    continue;
                }
                let mut done = HashMap::new();
                let body = this.replace(checker, body, &own, mentions, &mut done)?;
                this.block.types[at].ctors[ctor].1 = checker.functions(&own, body)?;
            }
            at += 1;
        }
        Ok(this)
    }

    /// Replaces nested types by their copies, from the outside to the inside
    /// and from left to right. That order determines the names of recursors.
    fn replace(
        &mut self,
        checker: &mut Checker<'_>,
        term: Term,
        own: &[Term],
        mentions: &mut Mentions,
        done: &mut HashMap<Term, Term>,
    ) -> Result<Term> {
        if !mentions.any(checker, term)? {
            return Ok(term);
        }
        if let Some(&new) = done.get(&term) {
            return Ok(new);
        }
        checker.store.step()?;
        let new = match self.copy(checker, term, own, mentions)? {
            Some(new) => new,
            None => {
                let node = checker.store.node(term);
                let mut change = |part: Term| self.replace(checker, part, own, mentions, done);
                let node = match node {
                    Node::App(function, argument) => {
                        Node::App(change(function)?, change(argument)?)
                    }
                    Node::Lam(ty, body) => Node::Lam(change(ty)?, change(body)?),
                    Node::Pi(ty, body) => Node::Pi(change(ty)?, change(body)?),
                    Node::Let(ty, value, body) => {
                        Node::Let(change(ty)?, change(value)?, change(body)?)
                    }
                    Node::Proj(name, index, value) => Node::Proj(name, index, change(value)?),
                    node => node,
                };
                checker.store.term(node)
            }
        };
        done.insert(term, new);
        Ok(new)
    }

    /// If the term is a nested type, returns its copy, which is made if
    /// necessary.
    fn copy(
        &mut self,
        checker: &mut Checker<'_>,
        term: Term,
        own: &[Term],
        mentions: &mut Mentions,
    ) -> Result<Option<Term>> {
        let (head, arguments) = checker.store.spine(term);
        let Node::Const(name, levels) = checker.store.node(head) else { return Ok(None) };
        let Some(constant) = checker.find(name) else { return Ok(None) };
        let Kind::Inductive(ty) = &constant.kind else { return Ok(None) };
        let count = ty.params as usize;
        if arguments.is_empty() || arguments.len() < count {
            return Ok(None);
        }
        let (filled, indices) = arguments.split_at(count);
        let mut is_nested = false;
        for &argument in filled {
            is_nested = is_nested || mentions.any(checker, argument)?;
        }
        if !is_nested {
            return Ok(None);
        }
        if filled.iter().any(|&argument| checker.store.loose(argument) > 0) {
            return reject("has a nested type whose parameters depend on local variables");
        }
        let applied = checker.store.apps(head, filled);
        let key = self.with_params(checker, applied, own)?;
        if !self.nested.iter().any(|&(nested, _)| nested == key) {
            let list = checker.store.list(levels).clone();
            // All types of the other block are copied, since they can refer to
            // each other.
            for &other in &ty.all {
                let constant = checker.get(other)?;
                let Kind::Inductive(ty) = &constant.kind else {
                    return reject("uses an inductive type with a broken declaration");
                };
                if ty.params as usize != count || constant.params.len() != list.len() {
                    return reject("uses an inductive type with a broken declaration");
                }
                let copy = checker.store.fresh_name();
                let instance = |checker: &mut Checker<'_>, constant: &Constant| {
                    let ty = checker.store.with_levels(constant.ty, &constant.params, &list)?;
                    let ty = fill_params(checker, ty, filled)?;
                    checker.functions(own, ty)
                };
                let copy_type = instance(checker, &constant)?;
                let original = checker.store.constant(other, levels);
                let original = checker.store.apps(original, filled);
                let original = self.with_params(checker, original, own)?;
                let position = self.nested.len();
                self.nested.push((original, copy));
                let mut ctors = Vec::with_capacity(ty.ctors.len());
                for &ctor in &ty.ctors {
                    let constant = checker.get(ctor)?;
                    if constant.params.len() != list.len() {
                        return reject("uses an inductive type with a broken declaration");
                    }
                    let name = checker.store.fresh_name();
                    self.ctors.insert(name, (position, ctor));
                    ctors.push((name, instance(checker, &constant)?));
                }
                let first = self.block.types[0].recursor;
                let recursor = checker.store.numbered(first, position + 1);
                mentions.names.push(copy);
                self.block.types.push(BlockType { name: copy, ty: copy_type, ctors, recursor });
            }
        }
        let Some(&(_, copy)) = self.nested.iter().find(|&&(nested, _)| nested == key) else {
            return reject("uses an inductive type with a broken declaration");
        };
        let levels = checker.store.params(&self.block.level_params);
        let copy = checker.store.constant(copy, levels);
        let copy = checker.store.apps(copy, own);
        Ok(Some(checker.store.apps(copy, indices)))
    }

    /// Puts the variables of the block in place of those of a constructor.
    fn with_params(&self, checker: &mut Checker<'_>, term: Term, own: &[Term]) -> Result<Term> {
        let term = checker.store.close(term, own)?;
        checker.store.open(term, &self.params)
    }

    /// Puts the original types in place of the copies in a recursor.
    pub fn restore(&self, checker: &mut Checker<'_>, recursor: Constant) -> Result<Constant> {
        let mut recursor = recursor;
        let Kind::Recursor(kind) = &mut recursor.kind else { return Ok(recursor) };
        kind.all = self.block.types[..self.original].iter().map(|ty| ty.name).collect();
        if self.nested.is_empty() {
            return Ok(recursor);
        }
        recursor.ty = self.restore_term(checker, recursor.ty)?;
        for rule in &mut kind.rules {
            rule.value = self.restore_term(checker, rule.value)?;
            if let Some(&(_, original)) = self.ctors.get(&rule.ctor) {
                rule.ctor = original;
            }
        }
        Ok(recursor)
    }

    fn restore_term(&self, checker: &mut Checker<'_>, term: Term) -> Result<Term> {
        let (mut variables, mut body) = (Vec::new(), term);
        let is_type = matches!(checker.store.node(term), Node::Pi(..));
        for _ in 0..self.block.params {
            let (Node::Pi(domain, inner) | Node::Lam(domain, inner)) = checker.store.node(body)
            else {
                return reject("has a recursor with too few parameters");
            };
            let ty = checker.store.open(domain, &variables)?;
            variables.push(checker.variable(ty));
            body = inner;
        }
        let body = checker.store.open(body, &variables)?;
        let mut nested = Vec::with_capacity(self.nested.len());
        for &(ty, _) in &self.nested {
            let ty = checker.store.close(ty, &self.params)?;
            nested.push(checker.store.open(ty, &variables)?);
        }
        let body = self.restore_inside(checker, body, &nested, &mut HashMap::new())?;
        if is_type {
            checker.functions(&variables, body)
        } else {
            checker.function(&variables, body)
        }
    }

    fn restore_inside(
        &self,
        checker: &mut Checker<'_>,
        term: Term,
        nested: &[Term],
        done: &mut HashMap<Term, Term>,
    ) -> Result<Term> {
        let node = checker.store.node(term);
        if matches!(node, Node::Bound(_) | Node::Free(_) | Node::Sort(_)) {
            return Ok(term);
        }
        if let Some(&new) = done.get(&term) {
            return Ok(new);
        }
        checker.store.step()?;
        let count = self.block.params as usize;
        let new = if let Some((name, _)) = checker.store.head_const(term)
            && let Some(original) = self.original(checker, name, nested)
        {
            let arguments = checker.store.spine(term).1;
            let Some(rest) = arguments.get(count..) else {
                return reject("has a nested type without its parameters");
            };
            checker.store.apps(original, rest)
        } else {
            let mut change = |part: Term| self.restore_inside(checker, part, nested, done);
            let node = match node {
                Node::App(function, argument) => Node::App(change(function)?, change(argument)?),
                Node::Lam(ty, body) => Node::Lam(change(ty)?, change(body)?),
                Node::Pi(ty, body) => Node::Pi(change(ty)?, change(body)?),
                Node::Let(ty, value, body) => Node::Let(change(ty)?, change(value)?, change(body)?),
                Node::Proj(name, index, value) => Node::Proj(name, index, change(value)?),
                node => node,
            };
            checker.store.term(node)
        };
        done.insert(term, new);
        Ok(new)
    }

    /// What a copied type or constructor stands for once it has its parameters.
    fn original(&self, checker: &mut Checker<'_>, name: Name, nested: &[Term]) -> Option<Term> {
        if let Some(at) = self.nested.iter().position(|&(_, copy)| copy == name) {
            return Some(nested[at]);
        }
        let &(at, ctor) = self.ctors.get(&name)?;
        let (head, arguments) = checker.store.spine(nested[at]);
        let Node::Const(_, levels) = checker.store.node(head) else { return None };
        let ctor = checker.store.constant(ctor, levels);
        Some(checker.store.apps(ctor, &arguments))
    }
}

/// Opens the first binders of a function type.
fn open_params(checker: &mut Checker<'_>, ty: Term, count: u32) -> Result<(Vec<Term>, Term)> {
    let (mut variables, mut body) = (Vec::with_capacity(count as usize), ty);
    for _ in 0..count {
        let Node::Pi(domain, inner) = checker.store.node(body) else {
            return reject("has a type or constructor with too few parameters");
        };
        let ty = checker.store.open(domain, &variables)?;
        variables.push(checker.variable(ty));
        body = inner;
    }
    let body = checker.store.open(body, &variables)?;
    Ok((variables, body))
}

/// Puts values in place of the first binders of a function type.
fn fill_params(checker: &mut Checker<'_>, ty: Term, values: &[Term]) -> Result<Term> {
    let mut body = ty;
    for _ in values {
        let Node::Pi(_, inner) = checker.store.node(body) else {
            return reject("uses an inductive type with a broken declaration");
        };
        body = inner;
    }
    checker.store.open(body, values)
}
