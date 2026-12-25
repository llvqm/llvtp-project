//! Types of terms.
//!
//! This and the next two modules follow `type_checker.cpp` in Lean closely: a
//! rule that is applied in another order can make a check run forever, and one
//! that is applied more often can accept what Lean rejects.

use std::collections::HashMap;
use std::sync::Arc;

use crate::control::{Result, reject};
use crate::env::{Constant, Environment, Found, Kind, Known};
use crate::memo::Memo;
use crate::store::{Level, Levels, Name, Node, Store, Term};

/// What differs between revisions of the theory. See docs/lean4-audit.md.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Rules {
    /// Recursors do not reduce a proof that they take apart.
    pub proofs_stay: bool,
    /// Whether eta applies to what a recursor takes apart depends on the
    /// recursor and not on the type.
    pub eta_by_recursor: bool,
    /// Eta applies to constructors that lack arguments.
    pub partial_eta: bool,
    /// Proofs are recognised before they are reduced at all.
    pub irrelevance_first: bool,
}

impl Rules {
    pub fn of_revision(revision: u32) -> Option<Self> {
        let new = match revision {
            1 => false,
            3 => true,
            _ => return None,
        };
        Some(Self {
            proofs_stay: new,
            eta_by_recursor: new,
            partial_eta: new,
            irrelevance_first: new,
        })
    }
}

/// Checks one declaration at a time.
pub(crate) struct Checker<'a> {
    pub env: &'a Environment,
    pub known: &'a Known,
    pub rules: Rules,
    pub store: Store<'a>,
    /// Constants of the inductive types being checked.
    pub temporary: HashMap<Name, Arc<Constant>>,
    /// Types of the free variables.
    pub free: Vec<Term>,
    /// Universe parameters that may be used.
    pub params: Arc<[Name]>,
    /// Set while comparing the type of an argument `eagerReduce _ _`.
    pub eager: bool,
    /// Types of terms: known to be correct, and assuming that they are.
    types: [Memo; 2],
    pub cores: Memo,
    pub normals: Memo,
    pub unfoldings: Memo,
    pub constant_types: Memo,
    pub known_equal: Memo,
    pub known_different: Memo,
}

impl<'a> Checker<'a> {
    pub fn new(env: &'a Environment, rules: Rules, store: Store<'a>) -> Self {
        Self {
            env,
            known: &env.known,
            rules,
            store,
            temporary: HashMap::new(),
            free: Vec::new(),
            params: Arc::new([]),
            eager: false,
            types: Default::default(),
            cores: Memo::default(),
            normals: Memo::default(),
            unfoldings: Memo::default(),
            constant_types: Memo::default(),
            known_equal: Memo::default(),
            known_different: Memo::default(),
        }
    }

    /// Prepares for the declaration at a position. Only what comes before it
    /// can be used.
    pub fn start(&mut self, declaration: u32) {
        self.store.clear();
        self.store.meter.current = declaration;
        self.free.clear();
        self.temporary.clear();
        self.params = Arc::new([]);
        self.eager = false;
        self.forget();
    }

    /// Clears caches, which is necessary whenever constants are added.
    pub fn forget(&mut self) {
        let [checked, assumed] = &mut self.types;
        for cache in [
            checked,
            assumed,
            &mut self.cores,
            &mut self.normals,
            &mut self.unfoldings,
            &mut self.constant_types,
            &mut self.known_equal,
            &mut self.known_different,
        ] {
            cache.clear();
        }
    }

    #[inline]
    pub fn find(&self, name: Name) -> Option<Found<'a>> {
        let env = self.env;
        match env.find(name) {
            Some((constant, at)) if at < self.store.meter.current => Some(Found::Loaded(constant)),
            _ if self.temporary.is_empty() => None,
            _ => self.temporary.get(&name).cloned().map(Found::Temporary),
        }
    }

    pub fn get(&self, name: Name) -> Result<Found<'a>> {
        match self.find(name) {
            Some(constant) => Ok(constant),
            None => reject(format!("unknown constant {}", self.store.display(name))),
        }
    }

    /// A new free variable.
    pub fn variable(&mut self, ty: Term) -> Term {
        self.free.push(ty);
        self.store.term(Node::Free(self.free.len() as u32 - 1))
    }

    /// Checks a term and returns its type. `params` are the universe parameters
    /// that it may use.
    pub fn check(&mut self, term: Term, params: &Arc<[Name]>) -> Result<Term> {
        if self.params != *params {
            // Only what was checked depends on the parameters.
            self.params = params.clone();
            self.types[0].clear();
        }
        self.infer(term, false)
    }

    /// The type of a term that is known to have one.
    #[inline]
    pub fn type_of(&mut self, term: Term) -> Result<Term> {
        self.infer(term, true)
    }

    /// The level of a type.
    pub fn sort_of(&mut self, ty: Term) -> Result<Level> {
        let sort = self.type_of(ty)?;
        self.expect_sort(sort)
    }

    pub fn is_proposition(&mut self, ty: Term) -> Result<bool> {
        let level = self.sort_of(ty)?;
        self.store.is_always_zero(level)
    }

    pub fn expect_sort(&mut self, term: Term) -> Result<Level> {
        if let Node::Sort(level) = self.store.node(term) {
            return Ok(level);
        }
        let normal = self.normal(term)?;
        match self.store.node(normal) {
            Node::Sort(level) => Ok(level),
            _ => reject("a type is expected"),
        }
    }

    fn expect_pi(&mut self, term: Term) -> Result<(Term, Term)> {
        if let Node::Pi(domain, body) = self.store.node(term) {
            return Ok((domain, body));
        }
        let normal = self.normal(term)?;
        match self.store.node(normal) {
            Node::Pi(domain, body) => Ok((domain, body)),
            _ => reject("something that is not a function has an argument"),
        }
    }

    fn infer(&mut self, term: Term, assume: bool) -> Result<Term> {
        if self.store.loose(term) > 0 {
            return reject("a variable is used outside its binder");
        }
        match self.store.node(term) {
            Node::Free(at) => return Ok(self.free[at as usize]),
            Node::Sort(level) => {
                if !assume {
                    self.check_level(level)?;
                }
                let level = self.store.succ(level);
                return Ok(self.store.sort(level));
            }
            Node::Nat(_) | Node::BigNat(_) => return self.literal_type(self.known.nat),
            Node::Str(_) => return self.literal_type(self.known.string),
            _ => {}
        }
        let key = u64::from(term.0);
        if let Some(ty) = self.types[0].get(key) {
            return Ok(Term(ty));
        }
        if assume && let Some(ty) = self.types[1].get(key) {
            return Ok(Term(ty));
        }
        self.store.step()?;
        let ty = match self.store.node(term) {
            Node::Const(name, levels) => self.constant_type(term, name, levels, assume)?,
            Node::App(function, argument) => self.application(term, function, argument, assume)?,
            Node::Lam(..) => self.lambda(term, assume)?,
            Node::Pi(..) => self.pi(term, assume)?,
            Node::Let(ty, value, body) => {
                if !assume {
                    let sort = self.infer(ty, false)?;
                    self.expect_sort(sort)?;
                    let found = self.infer(value, false)?;
                    if !self.equal(found, ty)? {
                        return reject("a local definition does not have the stated type");
                    }
                }
                let body = self.store.open(body, &[value])?;
                self.infer(body, assume)?
            }
            Node::Proj(name, index, value) => self.projection(name, index, value, assume)?,
            Node::Bound(_)
            | Node::Free(_)
            | Node::Sort(_)
            | Node::Nat(_)
            | Node::BigNat(_)
            | Node::Str(_) => unreachable!("handled above"),
        };
        self.types[usize::from(assume)].insert(key, ty.0);
        Ok(ty)
    }

    fn check_level(&mut self, level: Level) -> Result<()> {
        let params = self.params.clone();
        match self.store.undeclared_param(level, &params)? {
            None => Ok(()),
            Some(name) => {
                reject(format!("unknown universe parameter {}", self.store.display(name)))
            }
        }
    }

    fn literal_type(&mut self, name: Name) -> Result<Term> {
        self.get(name)?;
        Ok(self.store.constant(name, Levels::NONE))
    }

    fn constant_type(
        &mut self,
        term: Term,
        name: Name,
        levels: Levels,
        assume: bool,
    ) -> Result<Term> {
        let constant = self.get(name)?;
        let list = self.store.list(levels).clone();
        if list.len() != constant.params.len() {
            let name = self.store.display(name);
            return reject(format!("{name} has a wrong number of universe levels"));
        }
        if !assume {
            for &level in list.iter() {
                self.check_level(level)?;
            }
        }
        let key = u64::from(term.0);
        if let Some(ty) = self.constant_types.get(key) {
            return Ok(Term(ty));
        }
        let ty = self.store.with_levels(constant.ty, &constant.params, &list)?;
        self.constant_types.insert(key, ty.0);
        Ok(ty)
    }

    fn application(
        &mut self,
        term: Term,
        function: Term,
        argument: Term,
        assume: bool,
    ) -> Result<Term> {
        if !assume {
            let function_type = self.infer(function, false)?;
            let (domain, body) = self.expect_pi(function_type)?;
            let found = self.infer(argument, false)?;
            let eager = self.store.head_const(argument).map(|(name, _)| name)
                == Some(self.known.eager_reduce)
                && self.store.argument_count(argument) == 2;
            let before = self.eager;
            self.eager |= eager;
            let fits = self.equal(found, domain);
            self.eager = before;
            if !fits? {
                return self.wrong_argument(function);
            }
            return self.store.open(body, &[argument]);
        }
        let (head, arguments) = self.store.spine(term);
        let mut ty = self.infer(head, true)?;
        // Arguments from `start` on have not been put into the type yet.
        let mut start = 0;
        for at in 0..arguments.len() {
            if let Node::Pi(_, body) = self.store.node(ty) {
                ty = body;
            } else {
                ty = self.store.open(ty, &arguments[start..at])?;
                ty = self.expect_pi(ty)?.1;
                start = at;
            }
        }
        self.store.open(ty, &arguments[start..])
    }

    fn wrong_argument<T>(&self, function: Term) -> Result<T> {
        let position = self.store.argument_count(function) + 1;
        let function = match self.store.head_const(function) {
            Some((name, _)) => self.store.display(name),
            None => "a function".to_owned(),
        };
        reject(format!("argument {position} of {function} has a wrong type"))
    }

    fn lambda(&mut self, term: Term, assume: bool) -> Result<Term> {
        let (mut variables, mut domains) = (Vec::new(), Vec::new());
        let mut body = term;
        while let Node::Lam(domain, inner) = self.store.node(body) {
            let ty = self.store.open(domain, &variables)?;
            if !assume {
                let sort = self.infer(ty, false)?;
                self.expect_sort(sort)?;
            }
            variables.push(self.variable(ty));
            domains.push(domain);
            body = inner;
        }
        let body = self.store.open(body, &variables)?;
        let ty = self.infer(body, assume)?;
        let ty = self.cheap_beta(ty);
        let mut ty = self.store.close(ty, &variables)?;
        for &domain in domains.iter().rev() {
            ty = self.store.term(Node::Pi(domain, ty));
        }
        Ok(ty)
    }

    fn pi(&mut self, term: Term, assume: bool) -> Result<Term> {
        let (mut variables, mut levels) = (Vec::new(), Vec::new());
        let mut body = term;
        while let Node::Pi(domain, inner) = self.store.node(body) {
            let ty = self.store.open(domain, &variables)?;
            let sort = self.infer(ty, assume)?;
            levels.push(self.expect_sort(sort)?);
            variables.push(self.variable(ty));
            body = inner;
        }
        let body = self.store.open(body, &variables)?;
        let sort = self.infer(body, assume)?;
        let mut level = self.expect_sort(sort)?;
        for &domain in levels.iter().rev() {
            level = self.store.imax(domain, level)?;
        }
        Ok(self.store.sort(level))
    }

    /// Applies a function whose body is a variable or does not use any, so that
    /// types do not collect useless parts.
    fn cheap_beta(&mut self, term: Term) -> Term {
        let (head, arguments) = self.store.spine(term);
        let (mut body, mut count) = (head, 0);
        while let Node::Lam(_, inner) = self.store.node(body)
            && count < arguments.len()
        {
            (body, count) = (inner, count + 1);
        }
        if count == 0 {
            term
        } else if self.store.loose(body) == 0 {
            self.store.apps(body, &arguments[count..])
        } else if let Node::Bound(index) = self.store.node(body) {
            self.store.apps(arguments[count - 1 - index as usize], &arguments[count..])
        } else {
            term
        }
    }

    fn projection(&mut self, name: Name, index: u32, value: Term, assume: bool) -> Result<Term> {
        let ty = self.infer(value, assume)?;
        let ty = self.normal(ty)?;
        let (head, arguments) = self.store.spine(ty);
        let wrong = |this: &Self| {
            reject(format!("field {index} of {} is not available", this.store.display(name)))
        };
        let Node::Const(found, levels) = self.store.node(head) else { return wrong(self) };
        if found != name {
            return wrong(self);
        }
        let structure = self.get(name)?;
        let Kind::Inductive(structure) = &structure.kind else { return wrong(self) };
        let params = structure.params as usize;
        let [ctor] = structure.ctors[..] else { return wrong(self) };
        if arguments.len() != params + structure.indices as usize {
            return wrong(self);
        }
        let ctor = self.store.constant(ctor, levels);
        let mut rest = self.type_of(ctor)?;
        for &argument in &arguments[..params] {
            rest = self.normal(rest)?;
            let Node::Pi(_, body) = self.store.node(rest) else { return wrong(self) };
            rest = self.store.open(body, &[argument])?;
        }
        // Data must not be taken out of a proof.
        let from_proof = self.is_proposition(ty)?;
        for before in 0..index {
            rest = self.normal(rest)?;
            let Node::Pi(domain, body) = self.store.node(rest) else { return wrong(self) };
            if self.store.loose(body) > 0 {
                if from_proof && !self.is_proposition(domain)? {
                    return wrong(self);
                }
                let field = self.store.term(Node::Proj(name, before, value));
                rest = self.store.open(body, &[field])?;
            } else {
                rest = body;
            }
        }
        rest = self.normal(rest)?;
        let Node::Pi(domain, _) = self.store.node(rest) else { return wrong(self) };
        if from_proof && !self.is_proposition(domain)? {
            return wrong(self);
        }
        Ok(domain)
    }
}
