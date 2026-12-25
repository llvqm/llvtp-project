//! The extension nodes of the draft profile for Rocq.
//!
//! This is the one place that knows how they are laid out. What does not have
//! exactly this form is refused, by the audit as well as by all that read them.

use std::collections::HashSet;

use llvtp_ir::{
    Decl, Expr, ExprId, ExtChild, ExtDecl, ExtNode, Head, IrError, Level, LevelId, Module,
    ModuleBuilder, NameId,
};

use crate::data::{self, Findings, is_known_form};

/// The name of the theory. It is a draft: neither the layout of its nodes nor its
/// revision numbers are fixed, and nothing that was made with it stays valid.
pub const THEORY: &str = "rocq-draft";

const TERM_MATCH: u32 = 1;
const TERM_FIX: u32 = 2;
const DECL_CONSTANT: u32 = 1;

/// Pattern matching without recursion, Rocq's `Case`.
///
/// The names that it binds are not stored. Rocq's kernel does not use them, and as
/// part of the node they would count as part of its meaning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Match {
    /// The inductive type, applied to its parameters but not to its indices.
    pub ty: ExprId,
    /// The type of the result. It binds the indices and then the value that is
    /// matched, so that it can depend on both.
    pub result: ExtChild,
    pub value: ExprId,
    /// One for each constructor, in order. Each binds the constructor's arguments
    /// without the parameters.
    pub branches: Vec<ExtChild>,
}

impl Match {
    pub fn read(node: &ExtNode) -> Option<Self> {
        let [ty, result, value, branches @ ..] = &*node.children else { return None };
        let fits = node.tag == TERM_MATCH
            && node.payload.is_empty()
            && ty.binders == 0
            && result.binders > 0
            && value.binders == 0;
        fits.then(|| Self {
            ty: ty.expr,
            result: *result,
            value: value.expr,
            branches: branches.to_vec(),
        })
    }

    pub fn node(self) -> ExtNode {
        let closed = |expr| ExtChild { binders: 0, expr };
        let mut children = vec![closed(self.ty), self.result, closed(self.value)];
        children.extend(self.branches);
        ExtNode { tag: TERM_MATCH, children: children.into(), payload: Box::default() }
    }
}

/// A function that calls itself, Rocq's `Fix` with a single function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fix {
    pub ty: ExprId,
    /// The function under one variable, which stands for itself.
    pub body: ExprId,
    /// The number of the argument that gets smaller with each call, from 0.
    pub argument: u32,
}

impl Fix {
    pub fn read(node: &ExtNode) -> Option<Self> {
        let [ty, body] = &*node.children else { return None };
        let argument = u32::from_le_bytes((*node.payload).try_into().ok()?);
        let fits = node.tag == TERM_FIX && ty.binders == 0 && body.binders == 1;
        fits.then_some(Self { ty: ty.expr, body: body.expr, argument })
    }

    pub fn node(self) -> ExtNode {
        let children =
            [ExtChild { binders: 0, expr: self.ty }, ExtChild { binders: 1, expr: self.body }];
        let payload = Box::new(self.argument.to_le_bytes());
        ExtNode { tag: TERM_FIX, children: children.into(), payload }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Relation {
    Less = 0,
    LessOrEqual = 1,
}

/// A relation between two universes that a declaration relies on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Constraint {
    pub left: LevelId,
    pub relation: Relation,
    pub right: LevelId,
}

/// A definition or a proof.
///
/// Its universe parameters are the universes that it introduces. Rocq's are global,
/// so every use of the constant has exactly these as arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Constant {
    pub head: Head,
    pub value: ExprId,
    /// Whether the value is hidden from conversion, as after `Qed`.
    pub is_opaque: bool,
    /// They are part of the declaration, so that its digest covers them.
    pub constraints: Vec<Constraint>,
}

impl Constant {
    pub fn read(module: &Module, decl: &ExtDecl) -> Option<Self> {
        let ([value, sides @ ..], [is_opaque, relations @ ..]) = (&*decl.exprs, &*decl.payload)
        else {
            return None;
        };
        if decl.tag != DECL_CONSTANT || *is_opaque > 1 || sides.len() != 2 * relations.len() {
            return None;
        }
        let level = |side: ExprId| {
            let Expr::Sort(level) = module.expr(side) else { return None };
            match module.levels()[level.index()] {
                Level::Succ(level) => Some(level),
                _ => None,
            }
        };
        let constraints: Vec<Constraint> = (sides.as_chunks::<2>().0.iter().zip(relations))
            .map(|([left, right], relation)| {
                let relation = match relation {
                    0 => Relation::Less,
                    1 => Relation::LessOrEqual,
                    _ => return None,
                };
                Some(Constraint { left: level(*left)?, relation, right: level(*right)? })
            })
            .collect::<Option<_>>()?;
        let mut seen = HashSet::new();
        let differ = constraints.iter().all(|constraint| seen.insert(*constraint));
        differ.then(|| Self {
            head: decl.head.clone(),
            value: *value,
            is_opaque: *is_opaque == 1,
            constraints,
        })
    }

    pub fn decl(self, builder: &mut ModuleBuilder) -> Result<Decl, IrError> {
        let mut exprs = vec![self.value];
        let mut payload = vec![u8::from(self.is_opaque)];
        for Constraint { left, relation, right } in self.constraints {
            // Universes are not terms, but the types of types are.
            for level in [left, right] {
                let level = builder.level(Level::Succ(level))?;
                exprs.push(builder.expr(Expr::Sort(level))?);
            }
            payload.push(relation as u8);
        }
        Ok(Decl::Ext(Box::new(ExtDecl {
            tag: DECL_CONSTANT,
            head: self.head,
            exprs: exprs.into(),
            payload: payload.into(),
        })))
    }
}

/// Which terms contain a `fix`, or a constant that does so in turn. `lasts` has the last
/// declaration that each term mentions, counted from 1.
fn recursive(module: &Module, lasts: &[usize]) -> Vec<bool> {
    // In this order everything that a term needs comes before it: its parts do in the
    // module, and the terms of a constant mention only what is before the constant.
    let mut order: Vec<usize> = (0..lasts.len()).collect();
    order.sort_by_key(|&at| lasts[at]);
    let mut found = vec![false; lasts.len()];
    let mut constants: Vec<Option<bool>> = vec![None; module.decls().len()];
    for at in order {
        let any = |parts: &[ExprId]| parts.iter().any(|part| found[part.index()]);
        found[at] = match module.exprs()[at] {
            Expr::BVar(_) | Expr::Sort(_) | Expr::NatLit(_) | Expr::StrLit(_) => false,
            Expr::Const(name, _) => match module.declaring(name).map(|id| id.index()) {
                // Of what is in another module, nothing is known here.
                None => true,
                Some(id) => *constants[id].get_or_insert_with(|| match &module.decls()[id] {
                    // Those that are allowed have none.
                    Decl::Inductive(_) => false,
                    decl => any(&decl.roots()),
                }),
            },
            Expr::App(left, right) => any(&[left, right]),
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => any(&[ty, body]),
            Expr::Let { ty, value, body, .. } => any(&[ty, value, body]),
            Expr::Proj { value, .. } => any(&[value]),
            Expr::Ext(id) => {
                let node = module.ext(id);
                node.tag == TERM_FIX || node.children.iter().any(|child| found[child.expr.index()])
            }
        };
    }
    found
}

pub(crate) fn inspect(module: &Module) -> Findings {
    // The last declaration that a term mentions, counted from 1, and whether all
    // of its extension nodes can be read.
    let mut facts: Vec<(usize, bool)> = Vec::with_capacity(module.exprs().len());
    let mut has_fix = false;
    for &expr in module.exprs() {
        let all = |parts: &[ExprId]| {
            (parts.iter().map(|part| facts[part.index()]))
                .fold((0, true), |left, right| (left.0.max(right.0), left.1 && right.1))
        };
        facts.push(match expr {
            Expr::BVar(_) | Expr::Sort(_) | Expr::NatLit(_) | Expr::StrLit(_) => (0, true),
            Expr::Const(name, _) => (module.declaring(name).map_or(0, |id| id.index() + 1), true),
            Expr::App(left, right) => all(&[left, right]),
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => all(&[ty, body]),
            Expr::Let { ty, value, body, .. } => all(&[ty, value, body]),
            Expr::Proj { value, .. } => all(&[value]),
            Expr::Ext(id) => {
                let node = module.ext(id);
                let parts: Vec<ExprId> = node.children.iter().map(|child| child.expr).collect();
                let (last, fit) = all(&parts);
                let is_fix = Fix::read(node).is_some();
                has_fix |= is_fix;
                (last, fit && (is_fix || Match::read(node).is_some()))
            }
        });
    }
    // Rocq 9.3.0 can accept a wrong `fix` if another one is in it, and it also finds
    // those in the constants that are used there. See docs/rocq-profile.md.
    if has_fix {
        let lasts: Vec<usize> = facts.iter().map(|(last, _)| *last).collect();
        let recursive = recursive(module, &lasts);
        let mut nested = vec![false; facts.len()];
        for (at, &expr) in module.exprs().iter().enumerate() {
            // This goes up to the declarations.
            nested[at] = match expr {
                Expr::App(left, right) => nested[left.index()] || nested[right.index()],
                Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => {
                    nested[ty.index()] || nested[body.index()]
                }
                Expr::Ext(id) => {
                    let node = module.ext(id);
                    let mut children = node.children.iter().map(|child| child.expr.index());
                    let is_fix = node.tag == TERM_FIX;
                    children.any(|child| nested[child] || is_fix && recursive[child])
                }
                _ => false,
            };
            facts[at].1 &= !nested[at];
        }
    }
    let is_set = |id| match module.expr(id) {
        Expr::Sort(level) => {
            matches!(module.levels()[level.index()], Level::Succ(LevelId::ZERO))
        }
        _ => false,
    };
    let data = data::plain(module, is_set);
    let fits = |number: usize, decl: &Decl| {
        let roots = decl.roots();
        let mut roots = roots.iter().map(|root| facts[root.index()]);
        match decl {
            // The IR allows an extension to mention itself, but only `fix` can say why
            // this ends.
            Decl::Ext(ext) => {
                roots.all(|(last, fit)| last < number && fit)
                    && Constant::read(module, ext).is_some()
            }
            // Rocq has no recursors in its kernel, and other values are not from it.
            Decl::Inductive(block) => {
                data[number - 1] || is_known_form(block) && roots.all(|(_, fit)| fit)
            }
            // The manifest does not have the others.
            _ => true,
        }
    };
    let malformed: Vec<NameId> = (1..)
        .zip(module.decls())
        .filter(|&(number, decl)| !fits(number, decl))
        .map(|(_, decl)| decl.name())
        .collect();
    Findings { malformed, data }
}
