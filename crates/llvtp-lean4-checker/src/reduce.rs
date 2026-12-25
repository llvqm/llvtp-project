//! Weak head normal forms.

use crate::control::{Result, limit};
use crate::env::{Found, Kind, QuotPart, Recursor, Rule};
use crate::infer::Checker;
use crate::nat::Nat;
use crate::store::{Level, Levels, Name, Node, Term};

/// How far [`Checker::core`] goes with what a recursor or a projection takes
/// apart: whether definitions in it are left alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Effort {
    Full,
    /// Definitions are not unfolded to find out what is projected.
    CheapProjections,
}

/// Results of arithmetic with more limbs are refused. This is 1 MiB; Lean stops
/// at 128 MiB.
const MAX_LIMBS: usize = 1 << 17;
/// Limit for operations whose time is not proportional to the size.
const MAX_LIMB_STEPS: usize = 1 << 32;

impl Checker<'_> {
    /// The normal form of a term's head.
    pub fn normal(&mut self, term: Term) -> Result<Term> {
        match self.store.node(term) {
            Node::Bound(_)
            | Node::Free(_)
            | Node::Sort(_)
            | Node::Pi(..)
            | Node::Lam(..)
            | Node::Nat(_)
            | Node::BigNat(_)
            | Node::Str(_) => return Ok(term),
            Node::App(..) | Node::Const(..) | Node::Let(..) | Node::Proj(..) => {}
        }
        let key = u64::from(term.0);
        if let Some(normal) = self.normals.get(key) {
            return Ok(Term(normal));
        }
        let mut current = term;
        let normal = loop {
            self.store.step()?;
            let core = self.core(current, Effort::Full)?;
            if let Some(value) = self.arithmetic(core)? {
                break value;
            }
            match self.unfold(core)? {
                Some(next) => current = next,
                None => break core,
            }
        };
        self.normals.insert(key, normal.0);
        Ok(normal)
    }

    /// Like [`Checker::normal`], but keeps the constant at the head.
    pub fn core(&mut self, term: Term, effort: Effort) -> Result<Term> {
        let mut current = term;
        loop {
            let node = self.store.node(current);
            if !matches!(node, Node::App(..) | Node::Let(..) | Node::Proj(..)) {
                break;
            }
            if let Some(core) = self.cores.get(u64::from(current.0)) {
                current = Term(core);
                break;
            }
            self.store.step()?;
            current = match node {
                Node::Let(_, value, body) => self.store.open(body, &[value])?,
                Node::Proj(name, index, value) => {
                    let value = match effort {
                        Effort::Full => self.normal(value)?,
                        Effort::CheapProjections => self.core(value, effort)?,
                    };
                    match self.field(value, name, index)? {
                        Some(field) => field,
                        None => break,
                    }
                }
                _ => {
                    let (head, arguments) = self.store.spine(current);
                    let function = self.core(head, effort)?;
                    let (mut body, mut count) = (function, 0);
                    while let Node::Lam(_, inner) = self.store.node(body)
                        && count < arguments.len()
                    {
                        (body, count) = (inner, count + 1);
                    }
                    if count > 0 {
                        let body = self.store.open(body, &arguments[..count])?;
                        self.store.apps(body, &arguments[count..])
                    } else if function != head {
                        self.store.apps(function, &arguments)
                    } else {
                        match self.eliminate(head, &arguments)? {
                            Some(next) => next,
                            None => break,
                        }
                    }
                }
            };
        }
        if effort == Effort::Full
            && matches!(self.store.node(term), Node::App(..) | Node::Let(..) | Node::Proj(..))
        {
            self.cores.insert(u64::from(term.0), current.0);
        }
        Ok(current)
    }

    /// A field of a constructor application.
    pub fn field(&mut self, value: Term, structure: Name, index: u32) -> Result<Option<Term>> {
        let mut value = value;
        if let Some(expanded) = self.string_constructor(value)? {
            value = self.normal(expanded)?;
        }
        let Some((name, _)) = self.store.head_const(value) else { return Ok(None) };
        let Some(ctor) = self.find(name) else { return Ok(None) };
        let Kind::Ctor(ctor) = &ctor.kind else { return Ok(None) };
        if ctor.inductive != structure {
            return Ok(None);
        }
        let arguments = self.store.spine(value).1;
        Ok(arguments.get(ctor.params as usize + index as usize).copied())
    }

    /// Computes with a recursor or an eliminator of quotients.
    fn eliminate(&mut self, head: Term, arguments: &[Term]) -> Result<Option<Term>> {
        let Node::Const(name, levels) = self.store.node(head) else { return Ok(None) };
        let known = self.known;
        if name == known.quot_lift || name == known.quot_ind {
            let major = if name == known.quot_lift { 5 } else { 4 };
            let part = if name == known.quot_lift { QuotPart::Lift } else { QuotPart::Ind };
            if arguments.len() <= major || !self.is_quot(name, part) {
                return Ok(None);
            }
            let value = self.normal(arguments[major])?;
            let (ctor, parts) = self.store.spine(value);
            return Ok(match (self.store.node(ctor), &parts[..]) {
                (Node::Const(ctor, _), &[_, _, element]) if self.is_quot(ctor, QuotPart::Ctor) => {
                    let result = self.store.app(arguments[3], element);
                    Some(self.store.apps(result, &arguments[major + 1..]))
                }
                _ => None,
            });
        }
        let Some(constant) = self.find(name) else { return Ok(None) };
        let Kind::Recursor(recursor) = &constant.kind else { return Ok(None) };
        let Some(&major) = arguments.get(recursor.major()) else { return Ok(None) };
        if self.store.list(levels).len() != constant.params.len() {
            return Ok(None);
        }
        let major = self.constructor_form(&constant, recursor, major)?;
        let (ctor, parts) = self.store.spine(major);
        let Node::Const(ctor, _) = self.store.node(ctor) else { return Ok(None) };
        let Some(rule) = recursor.rules.iter().find(|rule| rule.ctor == ctor) else {
            return Ok(None);
        };
        // With nested types, a constructor can have other parameters than the
        // recursor. So fields are counted from the end.
        let Some(params) = parts.len().checked_sub(rule.fields as usize) else { return Ok(None) };
        let value = self.rule_value(&constant, rule, levels)?;
        let before = recursor.major() - recursor.indices as usize;
        let result = self.store.apps(value, &arguments[..before]);
        let result = self.store.apps(result, &parts[params..]);
        Ok(Some(self.store.apps(result, &arguments[recursor.major() + 1..])))
    }

    pub fn is_quot(&self, name: Name, part: QuotPart) -> bool {
        self.find(name).is_some_and(|constant| constant.kind == Kind::Quot(part))
    }

    fn rule_value(&mut self, constant: &Found<'_>, rule: &Rule, levels: Levels) -> Result<Term> {
        // Terms and lists of levels are numbered separately, so mark the key.
        let key = 1 << 63 | crate::memo::pair(rule.value.0 & (u32::MAX >> 1), levels.0);
        let cacheable = rule.value.0 >> 31 == 0;
        if cacheable && let Some(value) = self.unfoldings.get(key) {
            return Ok(Term(value));
        }
        let list = self.store.list(levels).clone();
        let value = self.store.with_levels(rule.value, &constant.params, &list)?;
        if cacheable {
            self.unfoldings.insert(key, value.0);
        }
        Ok(value)
    }

    /// Brings what a recursor takes apart into the form of a constructor
    /// application, if possible.
    fn constructor_form(
        &mut self,
        constant: &Found<'_>,
        recursor: &Recursor,
        major: Term,
    ) -> Result<Term> {
        let mut major = major;
        let inductive = self.major_inductive(constant, recursor);
        if recursor.k
            && let Some(inductive) = inductive
        {
            major = self.only_constructor(recursor, inductive, major)?;
        }
        let proof = self.rules.proofs_stay && {
            let ty = self.type_of(major)?;
            self.is_proposition(ty)?
        };
        if !proof {
            major = self.normal(major)?;
        }
        if let Some(expanded) = self.nat_constructor(major)? {
            return Ok(expanded);
        }
        if let Some(expanded) = self.string_constructor(major)? {
            return self.normal(expanded);
        }
        match inductive {
            Some(inductive) => self.eta_major(constant, recursor, inductive, major),
            None => Ok(major),
        }
    }

    /// The type that a recursor takes apart, as its own type says.
    fn major_inductive(&self, constant: &Found<'_>, recursor: &Recursor) -> Option<Name> {
        let mut ty = constant.ty;
        for _ in 0..recursor.major() {
            let Node::Pi(_, body) = self.store.node(ty) else { return None };
            ty = body;
        }
        let Node::Pi(domain, _) = self.store.node(ty) else { return None };
        self.store.head_const(domain).map(|(name, _)| name)
    }

    /// Replaces a proof by the only constructor that its type can have, which
    /// proof irrelevance permits if the types agree.
    fn only_constructor(
        &mut self,
        recursor: &Recursor,
        inductive: Name,
        major: Term,
    ) -> Result<Term> {
        let ty = self.type_of(major)?;
        let ty = self.normal(ty)?;
        let (head, arguments) = self.store.spine(ty);
        let Node::Const(found, levels) = self.store.node(head) else { return Ok(major) };
        if found != inductive {
            return Ok(major);
        }
        let constant = self.get(inductive)?;
        let Kind::Inductive(inductive) = &constant.kind else { return Ok(major) };
        let Some(&ctor) = inductive.ctors.first() else { return Ok(major) };
        let Some(params) = arguments.get(..recursor.params as usize) else { return Ok(major) };
        let ctor = self.store.constant(ctor, levels);
        let ctor = self.store.apps(ctor, params);
        let expected = self.type_of(ctor)?;
        Ok(if self.equal(ty, expected)? { ctor } else { major })
    }

    /// Expands a value of a structure to a constructor application with its
    /// projections.
    fn eta_major(
        &mut self,
        constant: &Found<'_>,
        recursor: &Recursor,
        inductive: Name,
        major: Term,
    ) -> Result<Term> {
        if !self.is_structure(inductive) || self.is_constructor(major) {
            return Ok(major);
        }
        let ty = self.type_of(major)?;
        let ty = self.normal(ty)?;
        let (head, arguments) = self.store.spine(ty);
        let Node::Const(found, levels) = self.store.node(head) else { return Ok(major) };
        if found != inductive {
            return Ok(major);
        }
        let excluded = if self.rules.eta_by_recursor {
            // A recursor into all universes has one parameter more than the
            // types that it was made for. With nested types, those can be
            // others than the one that is taken apart.
            let Some(&first) = recursor.all.first() else { return Ok(major) };
            self.get(first)?.params.len() == constant.params.len()
        } else {
            self.is_proposition(ty)?
        };
        if excluded {
            return Ok(major);
        }
        let structure = self.get(inductive)?;
        let Kind::Inductive(structure) = &structure.kind else { return Ok(major) };
        let Some(&name) = structure.ctors.first() else { return Ok(major) };
        let ctor = self.get(name)?;
        let Kind::Ctor(ctor) = &ctor.kind else { return Ok(major) };
        let params = &arguments[..arguments.len().min(ctor.params as usize)];
        let mut result = self.store.constant(name, levels);
        result = self.store.apps(result, params);
        for index in 0..ctor.fields {
            let field = self.store.term(Node::Proj(inductive, index, major));
            result = self.store.app(result, field);
        }
        Ok(result)
    }

    /// Whether the type has one constructor, no indices and no recursion.
    pub fn is_structure(&self, name: Name) -> bool {
        self.find(name).is_some_and(|constant| match &constant.kind {
            Kind::Inductive(ty) => ty.ctors.len() == 1 && ty.indices == 0 && !ty.is_rec,
            _ => false,
        })
    }

    fn is_constructor(&self, term: Term) -> bool {
        let constant = self.store.head_const(term).and_then(|(name, _)| self.find(name));
        constant.is_some_and(|constant| matches!(constant.kind, Kind::Ctor(_)))
    }

    /// Replaces a constant at the head by its definition.
    pub fn unfold(&mut self, term: Term) -> Result<Option<Term>> {
        let head = self.store.head(term);
        let Node::Const(name, levels) = self.store.node(head) else { return Ok(None) };
        let Some(constant) = self.find(name) else { return Ok(None) };
        let Some((value, _)) = constant.unfolding() else { return Ok(None) };
        let list = self.store.list(levels).clone();
        if list.len() != constant.params.len() {
            return Ok(None);
        }
        let key = u64::from(head.0);
        let value = match self.unfoldings.get(key) {
            Some(value) => Term(value),
            None => {
                let value = self.store.with_levels(value, &constant.params, &list)?;
                self.unfoldings.insert(key, value.0);
                value
            }
        };
        if head == term {
            return Ok(Some(value));
        }
        let arguments = self.store.spine(term).1;
        Ok(Some(self.store.apps(value, &arguments)))
    }

    /// The value of a literal or of `Nat.zero`.
    fn numeral(&self, term: Term) -> Option<Nat> {
        match self.store.node(term) {
            Node::Nat(value) => Some(Nat::from(value)),
            Node::BigNat(id) => Some(self.store.big_nat(id).clone()),
            Node::Const(name, Levels::NONE) if name == self.known.nat_zero => Some(Nat::default()),
            _ => None,
        }
    }

    /// Computes operations on literals.
    pub fn arithmetic(&mut self, term: Term) -> Result<Option<Term>> {
        let Node::App(function, right) = self.store.node(term) else { return Ok(None) };
        let known = self.known;
        let (name, left) = match self.store.node(function) {
            Node::Const(name, Levels::NONE) if name == known.nat_succ => {
                let argument = self.normal(right)?;
                let Some(value) = self.numeral(argument) else { return Ok(None) };
                return self.number(value.add(&Nat::from(1))).map(Some);
            }
            Node::App(function, left) => match self.store.node(function) {
                Node::Const(name, Levels::NONE) => (name, left),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        type Operation = fn(&Nat, &Nat) -> Nat;
        let operation: Option<Operation> = match name {
            _ if name == known.nat_add => Some(Nat::add),
            _ if name == known.nat_sub => Some(Nat::sub),
            _ if name == known.nat_mul => Some(Nat::mul),
            _ if name == known.nat_gcd => Some(Nat::gcd),
            _ if name == known.nat_mod => Some(|left, right| left.div_rem(right).1),
            _ if name == known.nat_div => Some(|left, right| left.div_rem(right).0),
            _ if name == known.nat_land => Some(|left, right| left.bitwise(right, |a, b| a & b)),
            _ if name == known.nat_lor => Some(|left, right| left.bitwise(right, |a, b| a | b)),
            _ if name == known.nat_xor => Some(|left, right| left.bitwise(right, |a, b| a ^ b)),
            _ if [
                known.nat_pow,
                known.nat_beq,
                known.nat_ble,
                known.nat_shift_left,
                known.nat_shift_right,
            ]
            .contains(&name) =>
            {
                None
            }
            _ => return Ok(None),
        };
        let left = self.normal(left)?;
        let Some(left) = self.numeral(left) else { return Ok(None) };
        let right = self.normal(right)?;
        let Some(right) = self.numeral(right) else { return Ok(None) };
        let steps = left.limbs().saturating_mul(right.limbs());
        // Euclid's algorithm may make one step for every binary digit.
        let steps = if name == known.nat_gcd { steps.saturating_mul(64) } else { steps };
        if steps > MAX_LIMB_STEPS {
            return limit("numbers are too large");
        }
        if let Some(operation) = operation {
            let result = operation(&left, &right);
            self.store.charge(steps + left.limbs() + right.limbs())?;
            return self.number(result).map(Some);
        }
        if name == known.nat_beq || name == known.nat_ble {
            let holds = if name == known.nat_beq { left == right } else { left <= right };
            let value = if holds { known.bool_true } else { known.bool_false };
            return Ok(Some(self.store.constant(value, Levels::NONE)));
        }
        if name == known.nat_shift_right {
            let bits = right.small().and_then(|bits| usize::try_from(bits).ok());
            return self.number(left.shr(bits.unwrap_or(usize::MAX))).map(Some);
        }
        let shift = name == known.nat_shift_left;
        if shift && left.is_zero() {
            return self.number(left).map(Some);
        }
        // Lean refuses larger operands, too, rather than calling them wrong.
        let count = right.small().filter(|&count| count <= u64::from(u32::MAX));
        let result = count.and_then(|count| {
            if shift {
                left.shl_within(count, MAX_LIMBS)
            } else {
                left.pow_within(count, MAX_LIMBS)
            }
        });
        let Some(result) = result else { return limit("numbers are too large") };
        if !shift {
            // The last multiplication takes most of the time.
            self.store.charge(result.limbs().saturating_mul(result.limbs()))?;
        }
        self.number(result).map(Some)
    }

    fn number(&mut self, value: Nat) -> Result<Term> {
        let limbs = value.limbs();
        if limbs > MAX_LIMBS {
            return limit("numbers are too large");
        }
        let term = self.store.nat(value);
        self.store.charge(limbs)?;
        Ok(term)
    }

    /// Writes a literal with a constructor.
    pub fn nat_constructor(&mut self, term: Term) -> Result<Option<Term>> {
        let below = match self.store.node(term) {
            Node::Nat(0) => {
                return Ok(Some(self.store.constant(self.known.nat_zero, Levels::NONE)));
            }
            Node::Nat(value) => Nat::from(value - 1),
            Node::BigNat(id) => self.store.big_nat(id).sub(&Nat::from(1)),
            _ => return Ok(None),
        };
        let below = self.number(below)?;
        let succ = self.store.constant(self.known.nat_succ, Levels::NONE);
        Ok(Some(self.store.app(succ, below)))
    }

    /// Writes a literal as a list of characters.
    pub fn string_constructor(&mut self, term: Term) -> Result<Option<Term>> {
        let Node::Str(text) = self.store.node(term) else { return Ok(None) };
        let (text, known) = (self.store.text_str(text).clone(), self.known);
        let zero = self.store.levels([Level::ZERO].into());
        let char = self.store.constant(known.char, Levels::NONE);
        let of_nat = self.store.constant(known.char_of_nat, Levels::NONE);
        let nil = self.store.constant(known.list_nil, zero);
        let cons = self.store.constant(known.list_cons, zero);
        let cons = self.store.app(cons, char);
        let mut list = self.store.app(nil, char);
        for char in text.chars().rev() {
            self.store.step()?;
            let code = self.store.term(Node::Nat(u32::from(char).into()));
            let char = self.store.app(of_nat, code);
            list = self.store.apps(cons, &[char, list]);
        }
        let string = self.store.constant(known.string_of_list, Levels::NONE);
        Ok(Some(self.store.app(string, list)))
    }
}
