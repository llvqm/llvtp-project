//! Substitution and abstraction.
//!
//! All three walks remember what they did with a term, so a term that occurs
//! many times is visited once.

use crate::control::Result;
use crate::memo::pair;
use crate::store::{Level, Name, Node, Store, Term};

impl Store<'_> {
    /// Replaces the variables of the outermost open binders. The last value is
    /// for the innermost binder. Values must have no loose variables.
    pub fn open(&mut self, term: Term, values: &[Term]) -> Result<Term> {
        if self.loose(term) == 0 || values.is_empty() {
            return Ok(term);
        }
        debug_assert!(values.iter().all(|&value| self.loose(value) == 0));
        self.walk.clear();
        self.open_under(term, values, 0)
    }

    fn open_under(&mut self, term: Term, values: &[Term], depth: u32) -> Result<Term> {
        if self.loose(term) <= depth {
            return Ok(term);
        }
        let node = self.node(term);
        if let Node::Bound(index) = node {
            let from_inside = (index - depth) as usize;
            return Ok(match values.len().checked_sub(from_inside + 1) {
                Some(at) => values[at],
                None => self.term(Node::Bound(index - values.len() as u32)),
            });
        }
        let key = pair(depth, term.0);
        if let Some(done) = self.walk.get(key) {
            return Ok(Term(done));
        }
        self.step()?;
        let new = self.map_children(node, depth, |this, child, depth| {
            this.open_under(child, values, depth)
        })?;
        self.walk.insert(key, new.0);
        Ok(new)
    }

    /// The inverse of [`Store::open`]: binds free variables, which must be in
    /// the order of their creation.
    pub fn close(&mut self, term: Term, variables: &[Term]) -> Result<Term> {
        if !self.has_free(term) || variables.is_empty() {
            return Ok(term);
        }
        debug_assert!(variables.is_sorted());
        self.walk.clear();
        self.close_under(term, variables, 0)
    }

    fn close_under(&mut self, term: Term, variables: &[Term], depth: u32) -> Result<Term> {
        if !self.has_free(term) {
            return Ok(term);
        }
        let node = self.node(term);
        if let Node::Free(_) = node {
            return Ok(match variables.iter().rposition(|&variable| variable == term) {
                Some(at) => {
                    let index = depth + (variables.len() - 1 - at) as u32;
                    self.term(Node::Bound(index))
                }
                None => term,
            });
        }
        let key = pair(depth, term.0);
        if let Some(done) = self.walk.get(key) {
            return Ok(Term(done));
        }
        self.step()?;
        let new = self.map_children(node, depth, |this, child, depth| {
            this.close_under(child, variables, depth)
        })?;
        self.walk.insert(key, new.0);
        Ok(new)
    }

    /// Replaces universe parameters.
    pub fn with_levels(&mut self, term: Term, params: &[Name], by: &[Level]) -> Result<Term> {
        if !self.has_param(term) || params.is_empty() {
            return Ok(term);
        }
        self.walk.clear();
        self.with_levels_inside(term, params, by)
    }

    fn with_levels_inside(&mut self, term: Term, params: &[Name], by: &[Level]) -> Result<Term> {
        if !self.has_param(term) {
            return Ok(term);
        }
        let key = u64::from(term.0);
        if let Some(done) = self.walk.get(key) {
            return Ok(Term(done));
        }
        self.step()?;
        let new = match self.node(term) {
            Node::Sort(level) => {
                let level = self.level_with(level, params, by)?;
                self.sort(level)
            }
            Node::Const(name, levels) => {
                let levels = self.levels_with(levels, params, by)?;
                self.constant(name, levels)
            }
            node => self.map_children(node, 0, |this, child, _| {
                this.with_levels_inside(child, params, by)
            })?,
        };
        self.walk.insert(key, new.0);
        Ok(new)
    }

    /// Rebuilds a term after changing its parts. The function gets each part and
    /// the number of binders around it.
    #[inline(always)]
    pub fn map_children(
        &mut self,
        node: Node,
        depth: u32,
        mut change: impl FnMut(&mut Self, Term, u32) -> Result<Term>,
    ) -> Result<Term> {
        let new = match node {
            Node::App(function, argument) => {
                Node::App(change(self, function, depth)?, change(self, argument, depth)?)
            }
            Node::Lam(ty, body) => {
                Node::Lam(change(self, ty, depth)?, change(self, body, depth + 1)?)
            }
            Node::Pi(ty, body) => {
                Node::Pi(change(self, ty, depth)?, change(self, body, depth + 1)?)
            }
            Node::Let(ty, value, body) => Node::Let(
                change(self, ty, depth)?,
                change(self, value, depth)?,
                change(self, body, depth + 1)?,
            ),
            Node::Proj(name, index, value) => Node::Proj(name, index, change(self, value, depth)?),
            Node::Bound(_)
            | Node::Free(_)
            | Node::Sort(_)
            | Node::Const(..)
            | Node::Nat(_)
            | Node::BigNat(_)
            | Node::Str(_) => node,
        };
        Ok(self.term(new))
    }
}
