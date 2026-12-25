//! Quotient types, which the theory has built in.

use crate::control::{Result, reject};
use crate::env::{Constant, Kind, QuotPart};
use crate::infer::Checker;
use crate::store::{Level, LevelNode, Name, Node, Term};

impl Checker<'_> {
    /// The type of functions from the free variables, first to last.
    pub fn functions(&mut self, variables: &[Term], result: Term) -> Result<Term> {
        self.bind(variables, result, Node::Pi)
    }

    /// A function of the free variables, first to last.
    pub fn function(&mut self, variables: &[Term], result: Term) -> Result<Term> {
        self.bind(variables, result, Node::Lam)
    }

    fn bind(
        &mut self,
        variables: &[Term],
        result: Term,
        binder: fn(Term, Term) -> Node,
    ) -> Result<Term> {
        let mut term = self.store.close(result, variables)?;
        for (at, &variable) in variables.iter().enumerate().rev() {
            let ty = self.type_of(variable)?;
            let ty = self.store.close(ty, &variables[..at])?;
            term = self.store.term(binder(ty, term));
        }
        Ok(term)
    }

    fn arrow(&mut self, from: Term, to: Term) -> Result<Term> {
        debug_assert_eq!((self.store.loose(from), self.store.loose(to)), (0, 0));
        Ok(self.store.term(Node::Pi(from, to)))
    }

    /// `α → α → Prop`
    fn relation(&mut self, ty: Term) -> Result<Term> {
        let prop = self.store.sort(Level::ZERO);
        let inner = self.arrow(ty, prop)?;
        self.arrow(ty, inner)
    }

    fn param_levels<const N: usize>(&mut self, constant: &Constant) -> Result<[Level; N]> {
        match <[Name; N]>::try_from(&constant.params[..]) {
            Ok(params) => Ok(params.map(|name| self.store.level(LevelNode::Param(name)))),
            Err(_) => reject("has a wrong number of universe parameters"),
        }
    }

    /// Checks that `Eq` is what the type of `Quot.lift` needs.
    ///
    /// It may be declared after `Quot`, whose type does not mention it, because then
    /// the order of their modules says nothing. This only compares what `Eq` is with
    /// what it has to be, and that does not depend on anything else. Whether it is
    /// correct is found out when its own turn comes.
    fn check_equality(&mut self) -> Result<()> {
        let wrong = || reject("needs the usual definition of Eq");
        let env = self.env;
        let Some((eq, _)) = env.find(self.known.eq) else { return wrong() };
        let Kind::Inductive(inductive) = &eq.kind else { return wrong() };
        let [refl] = inductive.ctors[..] else { return wrong() };
        let Some((refl, _)) = env.find(refl) else { return wrong() };
        for (constant, is_type) in [(eq, true), (refl, false)] {
            let [level] = self.param_levels(constant)?;
            let sort = self.store.sort(level);
            let alpha = self.variable(sort);
            let expected = if is_type {
                let relation = self.relation(alpha)?;
                self.functions(&[alpha], relation)?
            } else {
                let a = self.variable(alpha);
                let levels = self.store.levels([level].into());
                let eq = self.store.constant(self.known.eq, levels);
                let result = self.store.apps(eq, &[alpha, a, a]);
                self.functions(&[alpha, a], result)?
            };
            if constant.ty != expected {
                return wrong();
            }
        }
        Ok(())
    }

    pub fn check_quotient(&mut self, constant: &Constant, part: QuotPart) -> Result<()> {
        let known = self.known;
        let name = match part {
            QuotPart::Type => known.quot,
            QuotPart::Ctor => known.quot_mk,
            QuotPart::Lift => known.quot_lift,
            QuotPart::Ind => known.quot_ind,
        };
        if constant.name != name {
            return reject("is not the quotient constant that it claims to be");
        }
        let (u, v) = if part == QuotPart::Lift {
            let [u, v] = self.param_levels(constant)?;
            (u, v)
        } else {
            let [u] = self.param_levels(constant)?;
            (u, u)
        };
        // {α : Sort u} (r : α → α → Prop)
        let sort = self.store.sort(u);
        let alpha = self.variable(sort);
        let relation = self.relation(alpha)?;
        let r = self.variable(relation);
        if part == QuotPart::Type {
            // Lean adds all four constants at once, so already the first one needs
            // what the type of `Quot.lift` mentions.
            self.check_equality()?;
            let expected = self.functions(&[alpha, r], sort)?;
            return self.expect_type(constant, expected);
        }
        if !self.is_quot(known.quot, QuotPart::Type) {
            return reject("needs Quot");
        }
        let levels = self.store.levels([u].into());
        let quot = self.store.constant(known.quot, levels);
        let quot = self.store.apps(quot, &[alpha, r]);
        let a = self.variable(alpha);
        let prop = self.store.sort(Level::ZERO);
        let expected = match part {
            QuotPart::Type => unreachable!("handled above"),
            // (a : α) : Quot r
            QuotPart::Ctor => self.functions(&[alpha, r, a], quot)?,
            // {β : Sort v} (f : α → β) :
            //   (∀ a b : α, r a b → f a = f b) → Quot r → β
            QuotPart::Lift => {
                let sort = self.store.sort(v);
                let beta = self.variable(sort);
                let arrow = self.arrow(alpha, beta)?;
                let f = self.variable(arrow);
                // Variables have to be bound in the order of their creation.
                let (a, b) = (self.variable(alpha), self.variable(alpha));
                let related = self.store.apps(r, &[a, b]);
                let levels = self.store.levels([v].into());
                let eq = self.store.constant(known.eq, levels);
                let (left, right) = (self.store.app(f, a), self.store.app(f, b));
                let same = self.store.apps(eq, &[beta, left, right]);
                let sound = self.arrow(related, same)?;
                let sound = self.functions(&[a, b], sound)?;
                let result = self.arrow(quot, beta)?;
                let result = self.arrow(sound, result)?;
                self.functions(&[alpha, r, beta, f], result)?
            }
            // {β : Quot r → Prop} : (∀ a : α, β (Quot.mk r a)) → ∀ q : Quot r, β q
            QuotPart::Ind => {
                if !self.is_quot(known.quot_mk, QuotPart::Ctor) {
                    return reject("needs Quot.mk");
                }
                let arrow = self.arrow(quot, prop)?;
                let beta = self.variable(arrow);
                let a = self.variable(alpha);
                let mk = self.store.constant(known.quot_mk, levels);
                let mk = self.store.apps(mk, &[alpha, r, a]);
                let holds = self.store.app(beta, mk);
                let holds = self.functions(&[a], holds)?;
                let q = self.variable(quot);
                let result = self.store.app(beta, q);
                let result = self.functions(&[q], result)?;
                let result = self.arrow(holds, result)?;
                self.functions(&[alpha, r, beta], result)?
            }
        };
        self.expect_type(constant, expected)
    }

    fn expect_type(&self, constant: &Constant, expected: Term) -> Result<()> {
        if constant.ty == expected { Ok(()) } else { reject("does not have the required type") }
    }
}
