//! Inductive types.
//!
//! A block of types is checked, and its recursors are worked out from it. They
//! must be the ones that the module has, term by term. This follows
//! `inductive.cpp` in Lean.

use std::sync::Arc;

use crate::control::{Result, reject};
use crate::env::{Constant, Ctor, Inductive, Kind, Recursor, Rule};
use crate::infer::Checker;
use crate::memo::{Memo, pair};
use crate::nested::Expansion;
use crate::store::{Level, LevelNode, Levels, Name, NameNode, Node, Term};

/// A type and the names and types of its constructors.
#[derive(Debug, Clone)]
pub(crate) struct BlockType {
    pub name: Name,
    pub ty: Term,
    pub ctors: Vec<(Name, Term)>,
    /// Name of the recursor.
    pub recursor: Name,
}

/// Types that are defined together.
#[derive(Debug, Clone)]
pub(crate) struct Block {
    pub level_params: Arc<[Name]>,
    pub params: u32,
    pub types: Vec<BlockType>,
}

/// What follows from a block.
#[derive(Debug)]
pub(crate) struct Consequences {
    pub indices: Vec<u32>,
    pub is_rec: bool,
    pub is_reflexive: bool,
    /// One for each type, in the same order.
    pub recursors: Vec<Constant>,
}

/// An argument of a constructor that is, or is a function to, a type of the
/// block.
struct Recursive {
    /// Arguments of the function.
    variables: Vec<Term>,
    /// Which type of the block it is.
    ty: usize,
    indices: Vec<Term>,
    /// The argument applied to the variables.
    value: Term,
}

/// A constructor with its parameters and fields as variables.
struct Opened {
    fields: Vec<Term>,
    recursive: Vec<Recursive>,
    indices: Vec<Term>,
}

/// Works out the consequences of one block, step by step.
struct Work<'c, 'a> {
    checker: &'c mut Checker<'a>,
    block: &'c Block,
    /// The block's own universe parameters as levels.
    levels: Levels,
    /// Variables for the parameters.
    params: Vec<Term>,
    /// The types without arguments.
    heads: Vec<Term>,
    indices: Vec<u32>,
    /// The universe that the types are in.
    level: Level,
    /// Which terms mention a type of the block.
    mentions: &'c mut Mentions,
}

/// Finds out which terms mention certain constants.
#[derive(Debug, Default)]
pub(crate) struct Mentions {
    pub names: Vec<Name>,
    known: Memo,
}

impl Mentions {
    /// Names may be added later if no term that was asked about has them.
    pub fn new(names: Vec<Name>) -> Self {
        Self { names, known: Memo::default() }
    }

    pub fn any(&mut self, checker: &mut Checker<'_>, term: Term) -> Result<bool> {
        let (first, second, third) = match checker.store.node(term) {
            Node::Const(name, _) => return Ok(self.names.contains(&name)),
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => (a, Some(b), None),
            Node::Let(a, b, c) => (a, Some(b), Some(c)),
            Node::Proj(_, _, value) => (value, None, None),
            _ => return Ok(false),
        };
        if let Some(known) = self.known.get(u64::from(term.0)) {
            return Ok(known == 1);
        }
        checker.store.step()?;
        let mut found = self.any(checker, first)?;
        for part in [second, third].into_iter().flatten() {
            found = found || self.any(checker, part)?;
        }
        self.known.insert(u64::from(term.0), found.into());
        Ok(found)
    }
}

impl Checker<'_> {
    /// Checks a block and compares everything that follows from it.
    pub fn check_inductive(
        &mut self,
        types: &[&Constant],
        ctors: &[&Constant],
        recursors: &[&Constant],
    ) -> Result<()> {
        let block = self.block(types, ctors)?;
        let mut mentions = Mentions::new(block.types.iter().map(|ty| ty.name).collect());
        self.check_occurrences(&block)?;
        let expansion = Expansion::new(self, &block, &mut mentions)?;
        let found = Work::new(self, &expansion.block, &mut mentions).run()?;
        self.temporary.clear();
        self.forget();

        let nested = (expansion.block.types.len() - block.types.len()) as u32;
        let mut expected_types = Vec::with_capacity(types.len());
        for (&constant, &indices) in types.iter().zip(&found.indices) {
            let Kind::Inductive(ty) = &constant.kind else { return wrong_block() };
            let kind = Kind::Inductive(Inductive {
                params: block.params,
                indices,
                nested,
                is_rec: found.is_rec,
                is_reflexive: found.is_reflexive,
                all: ty.all.clone(),
                ctors: ty.ctors.clone(),
            });
            expected_types.push(Constant { kind, ..constant.clone() });
        }
        let mut expected = Vec::with_capacity(found.recursors.len());
        for recursor in found.recursors {
            expected.push(expansion.restore(self, recursor)?);
        }
        if nested > 0 {
            // The copies of nested types have hidden some terms, so check what
            // results from putting the originals back.
            for constant in expected_types.iter().chain(ctors.iter().copied()).chain(&expected) {
                self.temporary.insert(constant.name, Arc::new(constant.clone()));
            }
            self.forget();
            for &(term, _) in &expansion.nested {
                self.check(term, &block.level_params)?;
            }
            for constant in ctors.iter().copied().chain(&expected) {
                let params: Arc<[Name]> = constant.params.clone().into();
                self.check(constant.ty, &params)?;
                if let Kind::Recursor(recursor) = &constant.kind {
                    for rule in &recursor.rules {
                        self.check(rule.value, &params)?;
                    }
                }
            }
        }

        if !types.iter().copied().eq(&expected_types) {
            return reject("has wrong properties recorded for its type");
        }
        if recursors.len() != expected.len() {
            return reject("has a wrong number of recursors");
        }
        for constant in recursors {
            if !expected.iter().any(|expected| expected == *constant) {
                let name = self.store.display(constant.name);
                return reject(format!("{name} is not the recursor that follows from the types"));
            }
        }
        Ok(())
    }

    /// Collects the constants of a block and checks how they refer to each
    /// other.
    fn block(&mut self, types: &[&Constant], ctors: &[&Constant]) -> Result<Block> {
        let Some(first) = types.first() else { return wrong_block() };
        let Kind::Inductive(Inductive { params, all, .. }) = &first.kind else {
            return wrong_block();
        };
        let mut names: Vec<Name> = first.params.to_vec();
        names.sort_unstable();
        names.dedup();
        if names.len() != first.params.len() {
            return reject("has the same universe parameter twice");
        }
        let mut block =
            Block { level_params: first.params.clone().into(), params: *params, types: Vec::new() };
        let mut rest = ctors.iter();
        for constant in types {
            let Kind::Inductive(ty) = &constant.kind else { return wrong_block() };
            if ty.params != *params || ty.all != *all || constant.params != first.params {
                return wrong_block();
            }
            let mut own = Vec::with_capacity(ty.ctors.len());
            for (index, &name) in (0..).zip(&ty.ctors) {
                self.store.step()?;
                let Some(constant) = rest.next() else { return wrong_block() };
                let Kind::Ctor(ctor) = &constant.kind else { return wrong_block() };
                let expected = Ctor {
                    inductive: types[block.types.len()].name,
                    index,
                    params: *params,
                    fields: self.count_binders(constant.ty)?.saturating_sub(*params),
                };
                if constant.name != name || *ctor != expected || constant.params != first.params {
                    return wrong_block();
                }
                own.push((name, constant.ty));
            }
            let recursor = self.store.child(constant.name, "rec");
            block.types.push(BlockType {
                name: constant.name,
                ty: constant.ty,
                ctors: own,
                recursor,
            });
        }
        if rest.next().is_some() || !all.iter().eq(block.types.iter().map(|ty| &ty.name)) {
            return wrong_block();
        }
        Ok(block)
    }

    fn count_binders(&mut self, ty: Term) -> Result<u32> {
        let (mut ty, mut count) = (ty, 0);
        while let Node::Pi(_, body) = self.store.node(ty) {
            self.store.step()?;
            (ty, count) = (body, count + 1);
        }
        Ok(count)
    }

    /// Wherever a constructor mentions a type of the block, it must be applied
    /// to the parameters and levels of the block. Later steps look at types in
    /// normal form only, where a wrong occurrence may have disappeared. Neither
    /// the types nor their constructors may use a reserved name.
    fn check_occurrences(&mut self, block: &Block) -> Result<()> {
        let levels = self.store.params(&block.level_params);
        // The types cannot mention each other, because they are not declared yet.
        // That is found later, so only the names are of interest here.
        let empty = Block {
            types: Vec::new(),
            params: block.params,
            level_params: block.level_params.clone(),
        };
        let mut visited = Memo::default();
        for ty in &block.types {
            self.check_occurrences_in(ty.ty, 0, &empty, levels, &mut visited)?;
        }
        visited.clear();
        for ty in &block.types {
            for &(_, ty) in &ty.ctors {
                self.check_occurrences_in(ty, 0, block, levels, &mut visited)?;
            }
        }
        Ok(())
    }

    fn check_occurrences_in(
        &mut self,
        term: Term,
        depth: u32,
        block: &Block,
        levels: Levels,
        visited: &mut Memo,
    ) -> Result<()> {
        let node = self.store.node(term);
        if matches!(node, Node::Bound(_) | Node::Sort(_) | Node::Nat(_) | Node::Str(_)) {
            return Ok(());
        }
        // A closed term cannot refer to an outer parameter. Keep the root
        // separate when it can introduce the parameters itself.
        let scope = if self.store.loose(term) != 0 {
            depth
        } else if block.params != 0 {
            depth.min(1)
        } else {
            0
        };
        let key = pair(scope, term.0);
        if visited.get(key).is_some() {
            return Ok(());
        }
        self.store.step()?;
        self.store.check_scratch(visited.len() + 1)?;
        visited.insert(key, 1);
        // Copies of nested types are kept apart by names that no module can
        // have. Lean uses this one and does not accept it in declarations.
        if let Node::Const(name, _) | Node::Proj(name, ..) = node {
            self.check_not_reserved(name)?;
        }
        let count = self.store.argument_count(term);
        if count <= block.params as usize
            && let Some((name, found)) = self.store.head_const(term)
            && block.types.iter().any(|ty| ty.name == name)
        {
            // The parts of this term are not visited, so also its name is not.
            self.check_not_reserved(name)?;
            let arguments = self.store.spine(term).1;
            let are_params = (0..block.params).zip(&arguments).all(|(at, &argument)| {
                depth > at && self.store.node(argument) == Node::Bound(depth - 1 - at)
            });
            if arguments.len() != block.params as usize || !are_params || found != levels {
                return reject("mentions one of its types with other parameters or levels");
            }
            return Ok(());
        }
        let parts: [Option<(Term, u32)>; 3] = match node {
            Node::App(function, argument) => [Some((function, 0)), Some((argument, 0)), None],
            Node::Lam(ty, body) | Node::Pi(ty, body) => [Some((ty, 0)), Some((body, 1)), None],
            Node::Let(ty, value, body) => [Some((ty, 0)), Some((value, 0)), Some((body, 1))],
            Node::Proj(_, _, value) => [Some((value, 0)), None, None],
            _ => [None; 3],
        };
        for (part, binders) in parts.into_iter().flatten() {
            self.check_occurrences_in(part, depth + binders, block, levels, visited)?;
        }
        Ok(())
    }

    fn check_not_reserved(&mut self, name: Name) -> Result<()> {
        let (mut name, mut parts) = (name, 0);
        while name != self.known.nested {
            name = match self.store.name_node(name) {
                NameNode::Str(parent, _) | NameNode::Num(parent, _) => parent,
                NameNode::Anonymous | NameNode::Fresh(_) => return self.store.steps(parts),
            };
            parts += 1;
        }
        reject("uses the reserved prefix _nested")
    }

    /// Removes notes to the elaborator, such as default values, that are
    /// wrapped around a type.
    fn without_notes(&self, ty: Term) -> Term {
        let (mut ty, known) = (ty, self.known);
        loop {
            let Node::App(function, last) = self.store.node(ty) else { return ty };
            ty = match self.store.node(function) {
                Node::Const(name, _) if name == known.out_param || name == known.semi_out_param => {
                    last
                }
                Node::App(function, inner) => match self.store.node(function) {
                    Node::Const(name, _) if name == known.opt_param || name == known.auto_param => {
                        inner
                    }
                    _ => return ty,
                },
                _ => return ty,
            };
        }
    }

    /// A variable for the argument of a function type.
    fn argument(&mut self, domain: Term) -> Term {
        let ty = self.without_notes(domain);
        self.variable(ty)
    }
}

fn wrong_block<T>() -> Result<T> {
    reject("does not have the parts that belong to its types")
}

impl<'c, 'a> Work<'c, 'a> {
    fn new(checker: &'c mut Checker<'a>, block: &'c Block, mentions: &'c mut Mentions) -> Self {
        let levels = checker.store.params(&block.level_params);
        Self {
            checker,
            block,
            levels,
            params: Vec::new(),
            heads: Vec::new(),
            indices: Vec::new(),
            level: Level::ZERO,
            mentions,
        }
    }

    fn run(mut self) -> Result<Consequences> {
        self.check_types()?;
        let is_rec = self.is_rec()?;
        let is_reflexive = self.is_reflexive()?;
        self.declare_types(is_rec, is_reflexive);
        self.check_ctors()?;
        self.declare_ctors()?;
        let into_all = self.eliminates_into_all()?;
        let recursors = self.recursors(into_all)?;
        self.check_recursors(&recursors)?;
        Ok(Consequences { indices: self.indices, is_rec, is_reflexive, recursors })
    }

    fn declare(&mut self, constant: Constant) {
        self.checker.temporary.insert(constant.name, Arc::new(constant));
    }

    /// Checks the types and finds their parameters, indices and universe.
    fn check_types(&mut self) -> Result<()> {
        let count = self.block.params as usize;
        for (at, block_type) in self.block.types.iter().enumerate() {
            self.checker.check(block_type.ty, &self.block.level_params)?;
            let mut ty = self.checker.normal(block_type.ty)?;
            let (mut params, mut indices) = (0, 0);
            while let Node::Pi(domain, body) = self.checker.store.node(ty) {
                self.checker.store.step()?;
                let variable = if params == count {
                    indices += 1;
                    self.checker.argument(domain)
                } else if at == 0 {
                    self.params.push(self.checker.argument(domain));
                    self.params[params]
                } else {
                    let expected = self.checker.type_of(self.params[params])?;
                    if !self.checker.equal(domain, expected)? {
                        return reject("has types with different parameters");
                    }
                    self.params[params]
                };
                params = (params + 1).min(count);
                ty = self.checker.store.open(body, &[variable])?;
                ty = self.checker.normal(ty)?;
            }
            if params != count || self.params.len() != count {
                return reject("has a type with too few parameters");
            }
            let level = self.checker.expect_sort(ty)?;
            if at == 0 {
                self.level = level;
            } else if !self.checker.store.same_level(level, self.level)? {
                return reject("has types in different universes");
            }
            self.indices.push(indices);
            self.heads.push(self.checker.store.constant(block_type.name, self.levels));
        }
        Ok(())
    }

    fn is_rec(&mut self) -> Result<bool> {
        for (_, ty) in self.block.types.iter().flat_map(|ty| &ty.ctors) {
            let mut ty = *ty;
            while let Node::Pi(domain, body) = self.checker.store.node(ty) {
                self.checker.store.step()?;
                if self.mentions.any(self.checker, domain)? {
                    return Ok(true);
                }
                ty = body;
            }
        }
        Ok(false)
    }

    /// Whether a constructor has a function to a type of the block as argument.
    fn is_reflexive(&mut self) -> Result<bool> {
        for (_, ty) in self.block.types.iter().flat_map(|ty| &ty.ctors) {
            // Putting variables in place changes neither whether an argument is
            // written as a function type nor what it mentions.
            let mut ty = *ty;
            while let Node::Pi(domain, body) = self.checker.store.node(ty) {
                self.checker.store.step()?;
                if matches!(self.checker.store.node(domain), Node::Pi(..))
                    && self.mentions.any(self.checker, domain)?
                {
                    return Ok(true);
                }
                ty = body;
            }
        }
        Ok(false)
    }

    fn declare_types(&mut self, is_rec: bool, is_reflexive: bool) {
        let all: Box<[Name]> = self.block.types.iter().map(|ty| ty.name).collect();
        for (block_type, &indices) in self.block.types.iter().zip(&self.indices.clone()) {
            self.declare(Constant {
                name: block_type.name,
                params: (*self.block.level_params).into(),
                ty: block_type.ty,
                kind: Kind::Inductive(Inductive {
                    params: self.block.params,
                    indices,
                    nested: 0,
                    is_rec,
                    is_reflexive,
                    all: all.clone(),
                    ctors: block_type.ctors.iter().map(|&(name, _)| name).collect(),
                }),
            });
        }
        self.checker.forget();
    }

    /// Whether the term is a type of the block with the right number of
    /// arguments, the parameters unchanged, and no type of the block in the
    /// indices.
    fn applied_type(&mut self, term: Term) -> Result<Option<(usize, Vec<Term>)>> {
        let (head, arguments) = self.checker.store.spine(term);
        let Some(at) = self.heads.iter().position(|&ty| ty == head) else { return Ok(None) };
        let count = self.params.len();
        if arguments.len() != count + self.indices[at] as usize
            || arguments[..count] != self.params[..]
        {
            return Ok(None);
        }
        let indices = arguments[count..].to_vec();
        for &index in &indices {
            if self.mentions.any(self.checker, index)? {
                return Ok(None);
            }
        }
        Ok(Some((at, indices)))
    }

    fn check_ctors(&mut self) -> Result<()> {
        let is_proposition = self.checker.store.is_always_zero(self.level)?;
        for (at, block_type) in self.block.types.iter().enumerate() {
            for &(name, ctor_type) in &block_type.ctors {
                let wrong = |this: &Self, what: &str| {
                    reject(format!("{} {what}", this.checker.store.display(name)))
                };
                self.checker.check(ctor_type, &self.block.level_params)?;
                let (mut ty, mut position) = (ctor_type, 0);
                while let Node::Pi(domain, body) = self.checker.store.node(ty) {
                    self.checker.store.step()?;
                    let variable = if let Some(&param) = self.params.get(position) {
                        let expected = self.checker.type_of(param)?;
                        if !self.checker.equal(domain, expected)? {
                            return wrong(self, "has other parameters than its type");
                        }
                        param
                    } else {
                        let level = self.checker.sort_of(domain)?;
                        if !is_proposition && !self.checker.store.is_at_least(self.level, level)? {
                            return wrong(self, "has a field in a universe that is too large");
                        }
                        if !self.is_positive(domain)? {
                            return wrong(self, "has a type of its block in a wrong position");
                        }
                        self.checker.argument(domain)
                    };
                    ty = self.checker.store.open(body, &[variable])?;
                    position += 1;
                }
                let result = self.applied_type(ty)?;
                if position < self.params.len() || result.is_none_or(|(found, _)| found != at) {
                    return wrong(self, "does not construct its type");
                }
            }
        }
        Ok(())
    }

    /// Whether types of the block occur only as results of a field.
    fn is_positive(&mut self, field: Term) -> Result<bool> {
        let mut ty = field;
        loop {
            self.checker.store.step()?;
            ty = self.checker.normal(ty)?;
            if !self.mentions.any(self.checker, ty)? {
                return Ok(true);
            }
            let Node::Pi(domain, body) = self.checker.store.node(ty) else {
                return Ok(self.applied_type(ty)?.is_some());
            };
            if self.mentions.any(self.checker, domain)? {
                return Ok(false);
            }
            let variable = self.checker.argument(domain);
            ty = self.checker.store.open(body, &[variable])?;
        }
    }

    fn declare_ctors(&mut self) -> Result<()> {
        for block_type in &self.block.types {
            for (index, &(name, ty)) in (0..).zip(&block_type.ctors) {
                let fields = self.checker.count_binders(ty)? - self.block.params;
                self.declare(Constant {
                    name,
                    params: (*self.block.level_params).into(),
                    ty,
                    kind: Kind::Ctor(Ctor {
                        inductive: block_type.name,
                        index,
                        params: self.block.params,
                        fields,
                    }),
                });
            }
        }
        self.checker.forget();
        Ok(())
    }

    /// Whether the recursors can produce values of all types, and not only
    /// proofs.
    fn eliminates_into_all(&mut self) -> Result<bool> {
        if self.checker.store.is_never_zero(self.level)? {
            return Ok(true);
        }
        let [block_type] = &self.block.types[..] else { return Ok(false) };
        let &[(_, ctor)] = &block_type.ctors[..] else { return Ok(block_type.ctors.is_empty()) };
        // Every field must be a proof or be determined by the type.
        let (mut ty, mut data) = (ctor, Vec::new());
        let mut position = 0;
        while let Node::Pi(domain, body) = self.checker.store.node(ty) {
            self.checker.store.step()?;
            let variable = self.checker.argument(domain);
            if position >= self.params.len() {
                let level = self.checker.sort_of(domain)?;
                if !self.checker.store.is_always_zero(level)? {
                    data.push(variable);
                }
            }
            ty = self.checker.store.open(body, &[variable])?;
            position += 1;
        }
        let arguments = self.checker.store.spine(ty).1;
        Ok(data.iter().all(|variable| arguments.contains(variable)))
    }

    /// Whether proofs can be replaced by the only constructor.
    fn is_k_target(&mut self) -> Result<bool> {
        let [block_type] = &self.block.types[..] else { return Ok(false) };
        let &[(_, ctor)] = &block_type.ctors[..] else { return Ok(false) };
        Ok(self.checker.store.is_always_zero(self.level)?
            && self.checker.count_binders(ctor)? <= self.block.params)
    }

    fn open_ctor(&mut self, ctor: Term) -> Result<Opened> {
        let (mut ty, mut position) = (ctor, 0);
        let (mut fields, mut recursive) = (Vec::new(), Vec::new());
        while let Node::Pi(domain, body) = self.checker.store.node(ty) {
            self.checker.store.step()?;
            let variable = match self.params.get(position) {
                Some(&param) => param,
                None => {
                    let field = self.checker.argument(domain);
                    fields.push(field);
                    if let Some(found) = self.recursive(field)? {
                        recursive.push(found);
                    }
                    field
                }
            };
            ty = self.checker.store.open(body, &[variable])?;
            position += 1;
        }
        match self.applied_type(ty)? {
            Some((_, indices)) => Ok(Opened { fields, recursive, indices }),
            None => reject("has a constructor that does not construct its type"),
        }
    }

    fn recursive(&mut self, field: Term) -> Result<Option<Recursive>> {
        let ty = self.checker.type_of(field)?;
        let mut ty = self.checker.normal(ty)?;
        // As in is_positive, a field that never mentions the block needs no binders opened.
        if !self.mentions.any(self.checker, ty)? {
            return Ok(None);
        }
        let mut variables = Vec::new();
        while let Node::Pi(domain, body) = self.checker.store.node(ty) {
            self.checker.store.step()?;
            let variable = self.checker.argument(domain);
            variables.push(variable);
            ty = self.checker.store.open(body, &[variable])?;
            ty = self.checker.normal(ty)?;
        }
        let Some((at, indices)) = self.applied_type(ty)? else { return Ok(None) };
        let value = self.checker.store.apps(field, &variables);
        Ok(Some(Recursive { variables, ty: at, indices, value }))
    }

    /// The universe parameter of recursors into all universes, chosen as Lean
    /// does.
    fn elimination_param(&mut self) -> Result<Name> {
        let mut text = "u".to_owned();
        for count in 1.. {
            self.checker.store.step()?;
            let name = self.checker.store.child(Name::ANONYMOUS, &text);
            if !self.block.level_params.contains(&name) {
                return Ok(name);
            }
            text = format!("u_{count}");
        }
        unreachable!("some name is not taken")
    }

    fn recursors(&mut self, into_all: bool) -> Result<Vec<Constant>> {
        let mut level_params = self.block.level_params.to_vec();
        let mut target = Level::ZERO;
        if into_all {
            let param = self.elimination_param()?;
            level_params.insert(0, param);
            target = self.checker.store.level(LevelNode::Param(param));
        }
        let target = self.checker.store.sort(target);
        let levels = self.checker.store.params(&level_params);
        let k = self.is_k_target()?;

        // For every type: what is to be shown, and for which indices and value.
        let (mut motives, mut subjects) = (Vec::new(), Vec::new());
        for (at, block_type) in self.block.types.iter().enumerate() {
            let mut ty = self.checker.normal(block_type.ty)?;
            let (mut position, mut indices) = (0, Vec::new());
            while let Node::Pi(domain, body) = self.checker.store.node(ty) {
                self.checker.store.step()?;
                let variable = match self.params.get(position) {
                    Some(&param) => param,
                    None => {
                        indices.push(self.checker.argument(domain));
                        indices[indices.len() - 1]
                    }
                };
                ty = self.checker.store.open(body, &[variable])?;
                ty = self.checker.normal(ty)?;
                position += 1;
            }
            let applied = self.checker.store.apps(self.heads[at], &self.params);
            let applied = self.checker.store.apps(applied, &indices);
            indices.push(self.checker.argument(applied));
            let ty = self.checker.functions(&indices, target)?;
            motives.push(self.checker.argument(ty));
            subjects.push(indices);
        }

        // For every constructor: what has to be shown for its values.
        let (mut opened, mut minors) = (Vec::new(), Vec::new());
        for (at, block_type) in self.block.types.iter().enumerate() {
            for &(name, ty) in &block_type.ctors {
                let ctor = self.open_ctor(ty)?;
                let mut arguments = ctor.fields.clone();
                for recursive in &ctor.recursive {
                    let motive = motives[recursive.ty];
                    let shown = self.checker.store.apps(motive, &recursive.indices);
                    let shown = self.checker.store.app(shown, recursive.value);
                    let ty = self.checker.functions(&recursive.variables, shown)?;
                    arguments.push(self.checker.argument(ty));
                }
                let value = self.checker.store.constant(name, self.levels);
                let value = self.checker.store.apps(value, &self.params);
                let value = self.checker.store.apps(value, &ctor.fields);
                let shown = self.checker.store.apps(motives[at], &ctor.indices);
                let shown = self.checker.store.app(shown, value);
                let ty = self.checker.functions(&arguments, shown)?;
                minors.push(self.checker.argument(ty));
                opened.push((name, ctor));
            }
        }

        let common = [&self.params[..], &motives, &minors].concat();
        let all: Box<[Name]> = self.block.types.iter().map(|ty| ty.name).collect();
        let (mut recursors, mut position) = (Vec::new(), 0);
        for (at, block_type) in self.block.types.iter().enumerate() {
            let mut rules = Vec::with_capacity(block_type.ctors.len());
            for (name, ctor) in &opened[position..position + block_type.ctors.len()] {
                let mut value = self.checker.store.apps(minors[position], &ctor.fields);
                for recursive in &ctor.recursive {
                    let recursor = self.block.types[recursive.ty].recursor;
                    let recursor = self.checker.store.constant(recursor, levels);
                    let result = self.checker.store.apps(recursor, &common);
                    let result = self.checker.store.apps(result, &recursive.indices);
                    let result = self.checker.store.app(result, recursive.value);
                    let result = self.checker.function(&recursive.variables, result)?;
                    value = self.checker.store.app(value, result);
                }
                let value = self.checker.function(&ctor.fields, value)?;
                let value = self.checker.function(&common, value)?;
                rules.push(Rule { ctor: *name, fields: ctor.fields.len() as u32, value });
                position += 1;
            }
            let result = self.checker.store.apps(motives[at], &subjects[at]);
            let ty = self.checker.functions(&subjects[at], result)?;
            let ty = self.checker.functions(&common, ty)?;
            recursors.push(Constant {
                name: block_type.recursor,
                params: level_params.clone().into(),
                ty,
                kind: Kind::Recursor(Recursor {
                    params: self.block.params,
                    indices: self.indices[at],
                    motives: motives.len() as u32,
                    minors: minors.len() as u32,
                    k,
                    all: all.clone(),
                    rules: rules.into(),
                }),
            });
        }
        Ok(recursors)
    }

    /// Makes sure that the recursors have correct types and that computing with
    /// them does not change the type of a term. This follows from how they were
    /// made, so a failure would be an error in this program.
    fn check_recursors(&mut self, recursors: &[Constant]) -> Result<()> {
        for recursor in recursors {
            self.declare(recursor.clone());
        }
        self.checker.forget();
        let Some(first) = recursors.first() else { return Ok(()) };
        let params: Arc<[Name]> = first.params.clone().into();
        let levels = self.checker.store.params(&params);
        for (recursor, block_type) in recursors.iter().zip(&self.block.types) {
            self.checker.check(recursor.ty, &params)?;
            let Kind::Recursor(kind) = &recursor.kind else { return wrong_block() };
            // The recursor applied to variables, up to the last minor premise.
            let mut ty = recursor.ty;
            let mut common = self.checker.store.constant(recursor.name, levels);
            for at in 0..(kind.params + kind.motives + kind.minors) as usize {
                let Node::Pi(domain, body) = self.checker.store.node(ty) else {
                    return wrong_block();
                };
                let variable = match self.params.get(at) {
                    Some(&param) => param,
                    None => self.checker.variable(domain),
                };
                ty = self.checker.store.open(body, &[variable])?;
                common = self.checker.store.app(common, variable);
            }
            for &(name, ty) in &block_type.ctors {
                let ctor = self.open_ctor(ty)?;
                let value = self.checker.store.constant(name, self.levels);
                let value = self.checker.store.apps(value, &self.params);
                let value = self.checker.store.apps(value, &ctor.fields);
                let applied = self.checker.store.apps(common, &ctor.indices);
                let applied = self.checker.store.app(applied, value);
                let expected = self.checker.type_of(applied)?;
                let result = self.checker.normal(applied)?;
                let found = self.checker.type_of(result)?;
                if result == applied || !self.checker.equal(found, expected)? {
                    let name = self.checker.store.display(name);
                    return reject(format!("computing with {name} changes the type"));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::AtomicU32;
    use std::time::{Duration, Instant};

    use super::*;
    use crate::Loader;
    use crate::control::{Control, Meter, Stop};
    use crate::env::Environment;
    use crate::infer::Rules;
    use crate::store::Store;

    fn checker<'a>(env: &'a Environment, control: &'a Control, limit: usize) -> Checker<'a> {
        let store = Store::new(&env.base, Meter::new(control, 1 << 20), limit);
        Checker::new(env, Rules::of_revision(3).unwrap(), store)
    }

    #[test]
    fn each_walk_over_constructor_fields_looks_at_the_clock() {
        let env = Loader::new(0).finish();
        let control = Control {
            deadline: Some(Instant::now() - Duration::from_secs(1)),
            end: AtomicU32::new(1),
        };
        let mut checker = checker(&env, &control, 1 << 20);
        let prop = checker.store.sort(Level::ZERO);
        let name = env.known.nat;
        let mut ty = checker.store.constant(name, Levels::NONE);
        for _ in 0..8192 {
            ty = checker.store.term(Node::Pi(prop, ty));
        }
        let block = Block {
            level_params: Arc::new([]),
            params: 0,
            types: vec![BlockType {
                name,
                ty: prop,
                ctors: vec![(env.known.nat_zero, ty)],
                recursor: Name::ANONYMOUS,
            }],
        };
        let late = Stop::Limit("out of time".into());
        assert_eq!(*checker.count_binders(ty).unwrap_err(), late);
        let mut mentions = Mentions::new(vec![name]);
        let mut work = Work::new(&mut checker, &block, &mut mentions);
        assert_eq!(*work.is_rec().unwrap_err(), late);
        assert_eq!(*work.is_reflexive().unwrap_err(), late);
    }

    #[test]
    fn shared_inductive_types_still_check_the_clock() {
        let env = Loader::new(0).finish();
        let control = Control {
            deadline: Some(Instant::now() - Duration::from_secs(1)),
            end: AtomicU32::new(1),
        };
        let mut checker = checker(&env, &control, 1 << 20);
        let prop = checker.store.sort(Level::ZERO);
        let mut ty = prop;
        for _ in 0..128 {
            ty = checker.store.term(Node::Pi(prop, ty));
        }
        let types = (0..64)
            .map(|_| BlockType {
                name: checker.store.fresh_name(),
                ty,
                ctors: Vec::new(),
                recursor: Name::ANONYMOUS,
            })
            .collect();
        let block = Block { level_params: Arc::new([]), params: 0, types };
        let mut mentions = Mentions::default();
        let mut work = Work::new(&mut checker, &block, &mut mentions);
        assert_eq!(*work.check_types().unwrap_err(), Stop::Limit("out of time".into()));
    }

    #[test]
    fn shared_function_fields_observe_the_term_limit() {
        let env = Loader::new(0).finish();
        let control = Control { deadline: None, end: AtomicU32::new(1) };
        let mut checker = checker(&env, &control, 2048);
        let prop = checker.store.sort(Level::ZERO);
        let name = checker.store.fresh_name();
        let ty = BlockType { name, ty: prop, ctors: Vec::new(), recursor: Name::ANONYMOUS };
        let block = Block { level_params: Arc::new([]), params: 0, types: vec![ty] };
        let mut mentions = Mentions::new(vec![name]);
        let mut work = Work::new(&mut checker, &block, &mut mentions);
        work.check_types().unwrap();
        work.declare_types(true, true);
        let (mut plain, mut recursive) = (prop, work.heads[0]);
        for _ in 0..128 {
            plain = work.checker.store.term(Node::Pi(prop, plain));
            recursive = work.checker.store.term(Node::Pi(prop, recursive));
        }
        let field = work.checker.argument(plain);
        let before = work.checker.free.len();
        assert!(work.recursive(field).unwrap().is_none());
        assert_eq!(work.checker.free.len(), before);
        let result = (0..64).try_for_each(|_| {
            let field = work.checker.argument(recursive);
            work.recursive(field).map(|value| assert!(value.is_some()))
        });
        assert_eq!(*result.unwrap_err(), Stop::Limit("too many terms".into()));
    }

    #[test]
    fn a_closed_field_type_is_visited_once_across_binders() {
        let env = Loader::new(0).finish();
        let control = Control { deadline: None, end: AtomicU32::new(1) };
        const SIZE: usize = 128;
        let mut checker = checker(&env, &control, 5 * SIZE);
        let prop = checker.store.sort(Level::ZERO);
        let bound = checker.store.term(Node::Bound(0));
        let one = checker.store.term(Node::Pi(prop, bound));
        let mut field = one;
        for _ in 0..SIZE {
            field = checker.store.term(Node::Pi(one, field));
        }
        let mut ty = checker.store.constant(env.known.nat, Levels::NONE);
        for _ in 0..SIZE {
            ty = checker.store.term(Node::Pi(field, ty));
        }
        let block = Block { level_params: Arc::new([]), params: 0, types: Vec::new() };
        let mut visited = Memo::default();
        checker.check_occurrences_in(ty, 0, &block, Levels::NONE, &mut visited).unwrap();
        // The two chains of binders, the innermost field type and the result.
        assert_eq!(visited.len(), 2 * SIZE + 2);
    }

    #[test]
    fn open_occurrences_at_different_depths_share_the_term_budget() {
        let env = Loader::new(0).finish();
        let control = Control { deadline: None, end: AtomicU32::new(1) };
        // Three terms and one name leave room for exactly two visits.
        let mut checker = checker(&env, &control, 6);
        let name = checker.store.fresh_name();
        let constant = checker.store.constant(name, Levels::NONE);
        let bound = checker.store.term(Node::Bound(0));
        let term = checker.store.app(constant, bound);
        let block = Block { level_params: Arc::new([]), params: 1, types: Vec::new() };
        let mut visited = Memo::default();
        checker.check_occurrences_in(term, 1, &block, Levels::NONE, &mut visited).unwrap();
        assert_eq!(visited.len(), 2);
        let error = checker.check_occurrences_in(term, 2, &block, Levels::NONE, &mut visited);
        assert_eq!(*error.unwrap_err(), Stop::Limit("too many terms".into()));
        assert_eq!(visited.len(), 2);
        visited.clear();
        checker.check_occurrences_in(term, 2, &block, Levels::NONE, &mut visited).unwrap();
    }

    #[test]
    fn only_the_outer_binder_introduces_the_parameter() {
        let env = Loader::new(0).finish();
        let control = Control { deadline: None, end: AtomicU32::new(1) };
        let mut checker = checker(&env, &control, 100);
        let prop = checker.store.sort(Level::ZERO);
        let name = checker.store.fresh_name();
        let block = Block {
            level_params: Arc::new([]),
            params: 1,
            types: vec![BlockType { name, ty: prop, ctors: Vec::new(), recursor: Name::ANONYMOUS }],
        };
        let constant = checker.store.constant(name, Levels::NONE);
        let bound = checker.store.term(Node::Bound(0));
        let result = checker.store.app(constant, bound);
        let ctor = checker.store.term(Node::Pi(prop, result));
        // Under another binder the same argument refers to a local variable.
        for (term, depth) in [(result, 2), (ctor, 1)] {
            let mut visited = Memo::default();
            checker.check_occurrences_in(ctor, 0, &block, Levels::NONE, &mut visited).unwrap();
            let error =
                checker.check_occurrences_in(term, depth, &block, Levels::NONE, &mut visited);
            assert!(matches!(*error.unwrap_err(), Stop::Rejected(_)));
        }
    }
}
