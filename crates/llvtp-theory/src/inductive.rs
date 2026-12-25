//! What is stored about inductive types besides their constructors.
//!
//! Lean's kernel computes some of these values itself when it adds a type, and
//! takes others, such as the universe parameters, from one type of a block for all
//! of them. Its checker does not compare all of them with an export, so a wrong
//! value would go unnoticed there, although others may rely on it.

use std::collections::HashMap;

use llvtp_ir::{Expr, ExprId, InductiveBlock, Module, Name, NameId};

/// Whether the values fit the rest of the block.
pub(crate) fn data_fits(module: &Module, block: &InductiveBlock) -> bool {
    shares_parameters(module, block) && properties_fit(module, block)
}

/// Whether all parts of a block have the same members and parameters. Only a
/// recursor may have one more universe parameter, which comes first.
fn shares_parameters(module: &Module, block: &InductiveBlock) -> bool {
    let Some(first) = block.types.first() else { return false };
    let (levels, count) = (&first.head.level_params, first.num_params);
    let is_all = |all: &[NameId]| all.iter().eq(block.types.iter().map(|ty| &ty.head.name));
    let types = block.types.iter().all(|ty| {
        let own = block.ctors.iter().filter(|ctor| ctor.inductive == ty.head.name);
        ty.head.level_params == *levels
            && ty.num_params == count
            && is_all(&ty.all)
            && own.zip(0..).all(|(ctor, index)| ctor.index == index)
    });
    types
        && block.ctors.iter().all(|ctor| {
            ctor.head.level_params == *levels
                && ctor.num_params == count
                && count.checked_add(ctor.num_fields) == Some(binders(module, ctor.head.ty))
        })
        && block.recursors.iter().all(|recursor| {
            let own = &recursor.head.level_params;
            (own == levels || own.split_first().is_some_and(|(_, rest)| *rest == **levels))
                && recursor.num_params == count
                && is_all(&recursor.all)
        })
}

fn binders(module: &Module, ty: ExprId) -> u32 {
    let (mut ty, mut count) = (ty, 0);
    while let Expr::Pi { body, .. } = module.expr(ty) {
        (ty, count) = (body, count + 1);
    }
    count
}

/// Whether the values fit that Lean computes from the constructors.
fn properties_fit(module: &Module, block: &InductiveBlock) -> bool {
    // Checkers do compare recursors, so those can be relied on. There is one
    // for each type and one for each type that the block is nested in.
    let Some(nested) = block.recursors.len().checked_sub(block.types.len()) else {
        return false;
    };
    let occurs = occurrences(module, block);
    block.types.iter().all(|ty| {
        let recursor = block.recursors.iter().find(|recursor| {
            matches!(module.names()[recursor.head.name.index()],
                Name::Str(prefix, last) if prefix == ty.head.name && module.string(last) == "rec")
        });
        // A type can be reflexive only by way of one that it is nested in,
        // whose declaration may be in another module.
        let reflexive = ty.is_reflexive == occurs.under_pi || (nested > 0 && ty.is_reflexive);
        recursor.is_some_and(|recursor| recursor.num_indices == ty.num_indices)
            && ty.num_nested as usize == nested
            && ty.is_rec == occurs.anywhere
            && reflexive
    })
}

struct Occurrences {
    /// A constructor has an argument whose type mentions a type of the block.
    anywhere: bool,
    /// Such an argument is itself a function.
    under_pi: bool,
}

/// Follows the definitions in Lean's `inductive.cpp`, which look at the terms as
/// they are, without reducing anything.
fn occurrences(module: &Module, block: &InductiveBlock) -> Occurrences {
    let names: Vec<NameId> = block.types.iter().map(|ty| ty.head.name).collect();
    let mut known = HashMap::new();
    let mut found = Occurrences { anywhere: false, under_pi: false };
    for ctor in &block.ctors {
        let mut rest = ctor.head.ty;
        while let Expr::Pi { ty, body, .. } = module.expr(rest) {
            if mentions(module, ty, &names, &mut known) {
                found.anywhere = true;
                found.under_pi |= matches!(module.expr(ty), Expr::Pi { .. });
            }
            rest = body;
        }
    }
    found
}

/// Whether a term contains one of the constants. Shared subterms are visited
/// once.
fn mentions(
    module: &Module,
    term: ExprId,
    names: &[NameId],
    known: &mut HashMap<ExprId, bool>,
) -> bool {
    let mut stack = vec![term];
    while let Some(&top) = stack.last() {
        if known.contains_key(&top) {
            stack.pop();
            continue;
        }
        let children: [Option<ExprId>; 3] = match module.expr(top) {
            Expr::App(left, right) => [Some(left), Some(right), None],
            Expr::Lam { ty, body, .. } | Expr::Pi { ty, body, .. } => [Some(ty), Some(body), None],
            Expr::Let { ty, value, body, .. } => [Some(ty), Some(value), Some(body)],
            Expr::Proj { value, .. } => [Some(value), None, None],
            Expr::Const(name, _) => {
                known.insert(top, names.contains(&name));
                continue;
            }
            // The audit refuses extension nodes in this theory anyway.
            Expr::BVar(_) | Expr::Sort(_) | Expr::NatLit(_) | Expr::StrLit(_) | Expr::Ext(_) => {
                known.insert(top, false);
                continue;
            }
        };
        let open = stack.len();
        stack.extend(children.into_iter().flatten().filter(|child| !known.contains_key(child)));
        if stack.len() == open {
            known.insert(top, children.into_iter().flatten().any(|child| known[&child]));
        }
    }
    known[&term]
}
