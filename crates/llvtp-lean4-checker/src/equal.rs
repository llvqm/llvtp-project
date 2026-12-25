//! Definitional equality.

use std::cmp::Ordering;

use crate::control::Result;
use crate::env::{Hint, Kind};
use crate::infer::Checker;
use crate::memo::pair;
use crate::reduce::Effort;
use crate::store::{Levels, Name, Node, Term};

/// What one step of unfolding found out.
enum Step {
    Decided(bool),
    /// There is nothing left to unfold.
    Stuck,
    Continue,
}

fn unordered(left: Term, right: Term) -> u64 {
    pair(left.0.min(right.0), left.0.max(right.0))
}

impl Checker<'_> {
    /// Whether two terms of the same type, or two types, are the same by
    /// computation. A negative answer can also mean that this was not found out.
    pub fn equal(&mut self, left: Term, right: Term) -> Result<bool> {
        let equal = self.compare(left, right)?;
        if equal && left != right {
            self.known_equal.insert(unordered(left, right), 1);
        }
        Ok(equal)
    }

    fn compare(&mut self, left: Term, right: Term) -> Result<bool> {
        self.store.step()?;
        if let Some(answer) = self.at_a_glance(left, right)? {
            return Ok(answer);
        }
        // Proofs by computation compare something with `true`.
        let is_true = Node::Const(self.known.bool_true, Levels::NONE);
        if (self.eager || !self.store.has_free(left)) && self.store.node(right) == is_true {
            let normal = self.normal(left)?;
            if normal == right {
                return Ok(true);
            }
        }
        if self.rules.irrelevance_first
            && let Some(answer) = self.are_proofs_equal(left, right)?
        {
            return Ok(answer);
        }
        let mut l = self.core(left, Effort::CheapProjections)?;
        let mut r = self.core(right, Effort::CheapProjections)?;
        if (l, r) != (left, right)
            && let Some(answer) = self.at_a_glance(l, r)?
        {
            return Ok(answer);
        }
        if !self.rules.irrelevance_first
            && let Some(answer) = self.are_proofs_equal(l, r)?
        {
            return Ok(answer);
        }
        if let Some(answer) = self.unfold_both(&mut l, &mut r)? {
            return Ok(answer);
        }
        match (self.store.node(l), self.store.node(r)) {
            (Node::Const(name, left), Node::Const(other, right))
                if name == other && self.store.same_levels(left, right)? =>
            {
                return Ok(true);
            }
            (Node::Free(left), Node::Free(right)) if left == right => return Ok(true),
            (Node::Proj(name, index, left), Node::Proj(other, position, right))
                if (name, index) == (other, position)
                    && self.are_projected_equal(left, right, name, index)? =>
            {
                return Ok(true);
            }
            _ => {}
        }
        let full = (self.core(l, Effort::Full)?, self.core(r, Effort::Full)?);
        if full != (l, r) {
            return self.compare(full.0, full.1);
        }

        // Neither side can be reduced further.
        if self.are_applications_equal(l, r)? || self.eta(l, r)? || self.eta(r, l)? {
            return Ok(true);
        }
        if self.structure_eta(l, r)? || self.structure_eta(r, l)? {
            return Ok(true);
        }
        if let Some(answer) = self.string_literal(l, r)? {
            return Ok(answer);
        }
        if let Some(answer) = self.string_literal(r, l)? {
            return Ok(answer);
        }
        self.are_units(l, r)
    }

    /// Cases that need no reduction of either side.
    fn at_a_glance(&mut self, left: Term, right: Term) -> Result<Option<bool>> {
        if left == right || self.known_equal.get(unordered(left, right)).is_some() {
            return Ok(Some(true));
        }
        Ok(match (self.store.node(left), self.store.node(right)) {
            (Node::Lam(..), Node::Lam(..)) | (Node::Pi(..), Node::Pi(..)) => {
                Some(self.are_binders_equal(left, right)?)
            }
            (Node::Sort(left), Node::Sort(right)) => Some(self.store.same_level(left, right)?),
            (
                Node::Nat(_) | Node::BigNat(_) | Node::Str(_),
                Node::Nat(_) | Node::BigNat(_) | Node::Str(_),
            ) => Some(false),
            _ => None,
        })
    }

    fn are_binders_equal(&mut self, left: Term, right: Term) -> Result<bool> {
        let (mut left, mut right) = (left, right);
        let mut variables = Vec::new();
        // Stands for variables that do not occur.
        let unused = self.store.term(Node::Sort(crate::store::Level::ZERO));
        while let (Node::Lam(domain, body), Node::Lam(other_domain, other_body))
        | (Node::Pi(domain, body), Node::Pi(other_domain, other_body)) =
            (self.store.node(left), self.store.node(right))
        {
            let mut ty = None;
            if domain != other_domain {
                let expected = self.store.open(other_domain, &variables)?;
                let found = self.store.open(domain, &variables)?;
                if !self.equal(found, expected)? {
                    return Ok(false);
                }
                ty = Some(expected);
            }
            let used = self.store.loose(body) > 0 || self.store.loose(other_body) > 0;
            variables.push(if used {
                let ty = match ty {
                    Some(ty) => ty,
                    None => self.store.open(other_domain, &variables)?,
                };
                self.variable(ty)
            } else {
                unused
            });
            (left, right) = (body, other_body);
        }
        let left = self.store.open(left, &variables)?;
        let right = self.store.open(right, &variables)?;
        self.equal(left, right)
    }

    /// All proofs of a proposition are equal. Nothing is decided about terms
    /// that are not proofs.
    fn are_proofs_equal(&mut self, left: Term, right: Term) -> Result<Option<bool>> {
        let ty = self.type_of(left)?;
        if !self.is_proposition(ty)? {
            return Ok(None);
        }
        let other = self.type_of(right)?;
        self.equal(ty, other).map(Some)
    }

    /// Unfolds definitions step by step until the sides are seen to be equal or
    /// different, or until none is left.
    fn unfold_both(&mut self, left: &mut Term, right: &mut Term) -> Result<Option<bool>> {
        loop {
            self.store.step()?;
            if self.is_zero(*left) && self.is_zero(*right) {
                return Ok(Some(true));
            }
            if let Some(l) = self.predecessor(*left)?
                && let Some(r) = self.predecessor(*right)?
            {
                return self.compare(l, r).map(Some);
            }
            if self.eager || !(self.store.has_free(*left) || self.store.has_free(*right)) {
                if let Some(value) = self.arithmetic(*left)? {
                    return self.compare(value, *right).map(Some);
                }
                if let Some(value) = self.arithmetic(*right)? {
                    return self.compare(*left, value).map(Some);
                }
            }
            match self.unfold_one(left, right)? {
                Step::Decided(answer) => return Ok(Some(answer)),
                Step::Stuck => return Ok(None),
                Step::Continue => {}
            }
        }
    }

    fn is_zero(&self, term: Term) -> bool {
        match self.store.node(term) {
            Node::Nat(value) => value == 0,
            Node::Const(name, Levels::NONE) => name == self.known.nat_zero,
            _ => false,
        }
    }

    fn predecessor(&mut self, term: Term) -> Result<Option<Term>> {
        Ok(match self.store.node(term) {
            Node::Nat(0) => None,
            Node::Nat(_) | Node::BigNat(_) => match self.nat_constructor(term)? {
                Some(successor) => return self.predecessor(successor),
                None => None,
            },
            Node::App(function, argument) => {
                let succ = Node::Const(self.known.nat_succ, Levels::NONE);
                (self.store.node(function) == succ).then_some(argument)
            }
            _ => None,
        })
    }

    fn unfolding_hint(&self, term: Term) -> Option<(Name, Hint)> {
        let (name, levels) = self.store.head_const(term)?;
        let constant = self.find(name)?;
        let (_, hint) = constant.unfolding()?;
        (self.store.list(levels).len() == constant.params.len()).then_some((name, hint))
    }

    /// Unfolds the head and reduces, but not under projections.
    fn unfolded(&mut self, term: Term) -> Result<Term> {
        match self.unfold(term)? {
            Some(value) => self.core(value, Effort::CheapProjections),
            None => Ok(term),
        }
    }

    /// Reduces a term whose head is a projection. It is better to do that first
    /// than to unfold the other side, which may be expensive.
    fn reduced_projection(&mut self, term: Term) -> Result<Option<Term>> {
        if !matches!(self.store.node(self.store.head(term)), Node::Proj(..)) {
            return Ok(None);
        }
        let core = self.core(term, Effort::Full)?;
        Ok((core != term).then_some(core))
    }

    fn unfold_one(&mut self, left: &mut Term, right: &mut Term) -> Result<Step> {
        match (self.unfolding_hint(*left), self.unfolding_hint(*right)) {
            (None, None) => return Ok(Step::Stuck),
            (Some(_), None) => match self.reduced_projection(*right)? {
                Some(reduced) => *right = reduced,
                None => *left = self.unfolded(*left)?,
            },
            (None, Some(_)) => match self.reduced_projection(*left)? {
                Some(reduced) => *left = reduced,
                None => *right = self.unfolded(*right)?,
            },
            (Some((name, hint)), Some((other, other_hint))) => {
                match hint.priority().cmp(&other_hint.priority()) {
                    Ordering::Greater => *left = self.unfolded(*left)?,
                    Ordering::Less => *right = self.unfolded(*right)?,
                    Ordering::Equal => {
                        // The same function with equal arguments need not be
                        // unfolded at all.
                        if name == other
                            && matches!(hint, Hint::Regular(_))
                            && matches!(self.store.node(*left), Node::App(..))
                            && matches!(self.store.node(*right), Node::App(..))
                            && self.known_different.get(unordered(*left, *right)).is_none()
                        {
                            if self.has_equal_arguments(*left, *right)? {
                                return Ok(Step::Decided(true));
                            }
                            self.known_different.insert(unordered(*left, *right), 1);
                        }
                        *left = self.unfolded(*left)?;
                        *right = self.unfolded(*right)?;
                    }
                }
            }
        }
        Ok(match self.at_a_glance(*left, *right)? {
            Some(answer) => Step::Decided(answer),
            None => Step::Continue,
        })
    }

    /// Whether two applications of the same constant have equal levels and equal
    /// arguments, beginning with the last.
    fn has_equal_arguments(&mut self, left: Term, right: Term) -> Result<bool> {
        let (left_head, left_arguments) = self.store.spine(left);
        let (right_head, right_arguments) = self.store.spine(right);
        let (Node::Const(_, left), Node::Const(_, right)) =
            (self.store.node(left_head), self.store.node(right_head))
        else {
            return Ok(false);
        };
        if !self.store.same_levels(left, right)? {
            return Ok(false);
        }
        for (&left, &right) in left_arguments.iter().rev().zip(right_arguments.iter().rev()) {
            if !self.equal(left, right)? {
                return Ok(false);
            }
        }
        Ok(left_arguments.len() == right_arguments.len())
    }

    /// Whether the same field of two structures is equal.
    fn are_projected_equal(
        &mut self,
        left: Term,
        right: Term,
        structure: Name,
        index: u32,
    ) -> Result<bool> {
        let (mut left, mut right) = (left, right);
        loop {
            self.store.step()?;
            match self.unfold_one(&mut left, &mut right)? {
                Step::Continue => {}
                Step::Decided(true) => return Ok(true),
                Step::Decided(false) | Step::Stuck => break,
            }
        }
        if let Some(l) = self.field(left, structure, index)?
            && let Some(r) = self.field(right, structure, index)?
        {
            return self.compare(l, r);
        }
        self.compare(left, right)
    }

    fn are_applications_equal(&mut self, left: Term, right: Term) -> Result<bool> {
        let (left_head, left_arguments) = self.store.spine(left);
        let (right_head, right_arguments) = self.store.spine(right);
        if left_arguments.is_empty()
            || right_arguments.is_empty()
            || !self.equal(left_head, right_head)?
            || left_arguments.len() != right_arguments.len()
        {
            return Ok(false);
        }
        for (&left, &right) in left_arguments.iter().zip(&right_arguments) {
            if !self.equal(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Compares a function with something that is not written as one.
    fn eta(&mut self, function: Term, other: Term) -> Result<bool> {
        if !matches!(self.store.node(function), Node::Lam(..))
            || matches!(self.store.node(other), Node::Lam(..))
        {
            return Ok(false);
        }
        let ty = self.type_of(other)?;
        let ty = self.normal(ty)?;
        let Node::Pi(domain, _) = self.store.node(ty) else { return Ok(false) };
        let argument = self.store.term(Node::Bound(0));
        let body = self.store.app(other, argument);
        let expanded = self.store.term(Node::Lam(domain, body));
        self.equal(function, expanded)
    }

    /// Compares something with a constructor application, field by field.
    fn structure_eta(&mut self, other: Term, value: Term) -> Result<bool> {
        let Some((name, _)) = self.store.head_const(value) else { return Ok(false) };
        let ctor = self.get(name)?;
        let Kind::Ctor(ctor) = &ctor.kind else { return Ok(false) };
        let expected = ctor.params as usize + ctor.fields as usize;
        let count = self.store.argument_count(value);
        if count > expected
            || (count < expected && !self.rules.partial_eta)
            || !self.is_structure(ctor.inductive)
        {
            return Ok(false);
        }
        let (mut other, mut value) = (other, value);
        let mut ty = self.type_of(value)?;
        let other_type = self.type_of(other)?;
        if !self.equal(other_type, ty)? {
            return Ok(false);
        }
        // Both sides get variables for the arguments that are missing.
        for _ in count..expected {
            let Node::Pi(domain, body) = self.store.node(ty) else { return Ok(false) };
            let variable = self.variable(domain);
            ty = self.store.open(body, &[variable])?;
            other = self.store.app(other, variable);
            value = self.store.app(value, variable);
        }
        let arguments = self.store.spine(value).1;
        for (index, &argument) in (0..).zip(&arguments[ctor.params as usize..]) {
            let field = self.store.term(Node::Proj(ctor.inductive, index, other));
            if !self.equal(field, argument)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Compares a string literal with a list of characters.
    fn string_literal(&mut self, literal: Term, other: Term) -> Result<Option<bool>> {
        let Node::App(function, _) = self.store.node(other) else { return Ok(None) };
        if self.store.node(function) != Node::Const(self.known.string_of_list, Levels::NONE) {
            return Ok(None);
        }
        let Some(expanded) = self.string_constructor(literal)? else { return Ok(None) };
        let expanded = self.normal(expanded)?;
        self.compare(expanded, other).map(Some)
    }

    /// All values of a structure without fields are equal.
    fn are_units(&mut self, left: Term, right: Term) -> Result<bool> {
        let ty = self.type_of(left)?;
        let ty = self.normal(ty)?;
        let Some((name, _)) = self.store.head_const(ty) else { return Ok(false) };
        if !self.is_structure(name) {
            return Ok(false);
        }
        let constant = self.get(name)?;
        let Kind::Inductive(structure) = &constant.kind else { return Ok(false) };
        let ctor = self.get(structure.ctors[0])?;
        if !matches!(&ctor.kind, Kind::Ctor(ctor) if ctor.fields == 0) {
            return Ok(false);
        }
        let other = self.type_of(right)?;
        self.compare(ty, other)
    }
}
