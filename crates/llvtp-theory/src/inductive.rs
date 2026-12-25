//! What is stored about inductive types besides their constructors.
//!
//! Lean's kernel computes some of these values itself when it adds a type, and
//! takes others, such as the universe parameters, from one type of a block for all
//! of them. Its checker does not compare all of them with an export, so a wrong
//! value would go unnoticed there, although others may rely on it.

use std::collections::HashMap;

use llvtp_ir::{Decl, Expr, ExprId, InductiveBlock, Module, Name, NameId, Recursor};

/// What the audit needs to know about the terms of a module. It is found out for
/// all of them at once, because types of constructors can share long parts.
#[derive(Debug)]
pub(crate) struct Terms(Vec<Facts>);

/// Numbers of declarations are counted from 1, and 0 means that there is none.
#[derive(Debug, Clone, Copy, Default)]
struct Facts {
    /// Number of function types at the start.
    binders: u32,
    /// The last declaration of an inductive type of this module that is mentioned.
    mentioned: u32,
    /// The same for the arguments of the function types at the start.
    in_arguments: u32,
    /// The same for those arguments that are functions themselves.
    under_pi: u32,
    /// The last of these for the types of the arguments, instead of the term itself.
    /// A recursor has an argument for each constructor, with the same arguments.
    in_minors: u32,
}

impl Terms {
    pub fn new(module: &Module) -> Self {
        let mut types = vec![0; module.names().len()];
        for (number, decl) in (1..).zip(module.decls()) {
            if let Decl::Inductive(block) = decl {
                block.types.iter().for_each(|ty| types[ty.head.name.index()] = number);
            }
        }
        let mut all: Vec<Facts> = Vec::with_capacity(module.exprs().len());
        for &expr in module.exprs() {
            // This follows the definitions in Lean's `inductive.cpp`, which look at
            // the terms as they are, without reducing anything.
            let mentioned =
                |parts: &[ExprId]| parts.iter().map(|part| all[part.index()].mentioned).max();
            let mentioned = match expr {
                Expr::App(left, right) => mentioned(&[left, right]),
                Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => mentioned(&[ty, body]),
                Expr::Let { ty, value, body, .. } => mentioned(&[ty, value, body]),
                Expr::Proj { value, .. } => mentioned(&[value]),
                Expr::Const(name, _) => Some(types[name.index()]),
                // The audit refuses extension nodes in this theory anyway.
                Expr::BVar(_)
                | Expr::Sort(_)
                | Expr::NatLit(_)
                | Expr::StrLit(_)
                | Expr::Ext(_) => None,
            };
            let mut facts = Facts { mentioned: mentioned.unwrap_or(0), ..Facts::default() };
            if let Expr::Pi { ty, body, .. } = expr {
                let (ty, rest) = (all[ty.index()], all[body.index()]);
                facts.binders = rest.binders + 1;
                facts.in_arguments = rest.in_arguments.max(ty.mentioned);
                let inner = if ty.binders > 0 { ty.mentioned } else { 0 };
                facts.under_pi = rest.under_pi.max(inner);
                facts.in_minors = rest.in_minors.max(ty.under_pi);
            }
            all.push(facts);
        }
        Self(all)
    }
}

/// Whether the values fit the rest of the block, which is declaration `number` of
/// the module, counted from 1.
pub(crate) fn data_fits(
    module: &Module,
    terms: &Terms,
    number: u32,
    block: &InductiveBlock,
) -> bool {
    shares_parameters(terms, block) && properties_fit(module, terms, number, block)
}

/// Whether all parts of a block have the same members and parameters. Only a
/// recursor may have one more universe parameter, which comes first.
fn shares_parameters(terms: &Terms, block: &InductiveBlock) -> bool {
    let Some(first) = block.types.first() else { return false };
    let (levels, count) = (&first.head.level_params, first.num_params);
    let is_all = |all: &[NameId]| all.iter().eq(block.types.iter().map(|ty| &ty.head.name));
    let types = block
        .types
        .iter()
        .all(|ty| ty.head.level_params == *levels && ty.num_params == count && is_all(&ty.all));
    // The constructors of each type are numbered from 0.
    let mut next: HashMap<NameId, u32> = block.types.iter().map(|ty| (ty.head.name, 0)).collect();
    let numbered = block.ctors.iter().all(|ctor| {
        next.get_mut(&ctor.inductive)
            .is_none_or(|next| std::mem::replace(next, *next + 1) == ctor.index)
    });
    types
        && numbered
        && block.ctors.iter().all(|ctor| {
            ctor.head.level_params == *levels
                && ctor.num_params == count
                && count.checked_add(ctor.num_fields) == Some(terms.0[ctor.head.ty.index()].binders)
        })
        && block.recursors.iter().all(|recursor| {
            let own = &recursor.head.level_params;
            (own == levels || own.split_first().is_some_and(|(_, rest)| *rest == **levels))
                && recursor.num_params == count
                && is_all(&recursor.all)
        })
}

/// Whether the values fit that Lean computes from the constructors.
fn properties_fit(module: &Module, terms: &Terms, number: u32, block: &InductiveBlock) -> bool {
    // Checkers do compare recursors, so those can be relied on. There is one
    // for each type and one for each type that the block is nested in.
    let Some(nested) = block.recursors.len().checked_sub(block.types.len()) else {
        return false;
    };
    // Terms can only mention this declaration and earlier ones, so if they mention
    // this one, then it is the last.
    let facts = || block.ctors.iter().map(|ctor| terms.0[ctor.head.ty.index()]);
    // A constructor has an argument whose type mentions a type of the block.
    let is_rec = facts().any(|facts| facts.in_arguments == number);
    // Such an argument is itself a function. This also counts for the types that the
    // block is nested in, whose declarations may be in another module. Each recursor
    // has all constructors of both, as they are for this block. What it has besides
    // them is no such function: a motive or an assumption of the induction does not
    // mention the block in the type of an argument that is a function.
    let is_reflexive = (block.recursors.first())
        .is_some_and(|first| terms.0[first.head.ty.index()].in_minors == number);
    let recursors: HashMap<NameId, &Recursor> = (block.recursors.iter())
        .filter_map(|recursor| match module.names()[recursor.head.name.index()] {
            Name::Str(prefix, last) if module.string(last) == "rec" => Some((prefix, recursor)),
            _ => None,
        })
        .collect();
    block.types.iter().all(|ty| {
        let recursor = recursors.get(&ty.head.name);
        recursor.is_some_and(|recursor| recursor.num_indices == ty.num_indices)
            && ty.num_nested as usize == nested
            && ty.is_rec == is_rec
            && ty.is_reflexive == is_reflexive
    })
}
