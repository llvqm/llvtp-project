//! The data types that the drafts for Rocq and Agda cover.

use llvtp_ir::{Decl, Expr, ExprId, InductiveBlock, Module, NameId};

/// Limit of steps through a module, so that shared terms do not cause much work.
pub(crate) const MAX_STEPS: usize = 16 << 20;

/// What a draft says about the declarations of a module.
#[derive(Debug, Default)]
pub(crate) struct Findings {
    /// Those that do not have the form of the profile.
    pub malformed: Vec<NameId>,
    /// For each declaration, whether it is a plain data type.
    pub data: Vec<bool>,
}

/// Which declarations are plain data types: a single type without parameters and
/// indices, in the lowest universe of types, whose constructors have only arguments of
/// the type itself or of such types before it.
///
/// For these the checks of a prover on inductive types are simple, and nothing that is
/// stored about them is left to believe.
pub(crate) fn plain(module: &Module, is_set: impl Fn(ExprId) -> bool) -> Vec<bool> {
    let mut steps = 0;
    let mut data = Vec::with_capacity(module.decls().len());
    for (number, decl) in module.decls().iter().enumerate() {
        let fits = match decl {
            Decl::Inductive(block) => {
                is_plain(module, block, number, &data, &is_set, &mut steps).unwrap_or(false)
            }
            _ => false,
        };
        data.push(fits);
    }
    data
}

fn is_plain(
    module: &Module,
    block: &InductiveBlock,
    number: usize,
    data: &[bool],
    is_set: impl Fn(ExprId) -> bool,
    steps: &mut usize,
) -> Option<bool> {
    let [ty] = &*block.types else { return None };
    let name = ty.head.name;
    // The type that a constant stands for, if it is one of those allowed here.
    let argument = |id| {
        let Expr::Const(argument, levels) = module.expr(id) else { return None };
        let at = module.declaring(argument)?.index();
        let itself = at == number;
        let Decl::Inductive(other) = &module.decls()[at] else { return None };
        let known = itself || data.get(at).copied().unwrap_or(false);
        let fits = known && other.types[0].head.name == argument;
        (fits && module.level_list(levels).is_empty()).then_some(itself)
    };
    let mut is_rec = false;
    for (index, ctor) in (0..).zip(&block.ctors) {
        let (mut rest, mut fields) = (ctor.head.ty, 0u32);
        while let Expr::Pi { ty, body, .. } = module.expr(rest) {
            *steps += 1;
            if *steps > MAX_STEPS {
                return None;
            }
            is_rec |= argument(ty)?;
            fields += 1;
            rest = body;
        }
        let fits = argument(rest) == Some(true)
            && ctor.head.level_params.is_empty()
            && ctor.inductive == name
            && (ctor.index, ctor.num_params, ctor.num_fields) == (index, 0, fields)
            && !ctor.is_unsafe;
        if !fits {
            return None;
        }
    }
    let same = ty.ctors.iter().eq(block.ctors.iter().map(|ctor| &ctor.head.name));
    Some(
        same && block.recursors.is_empty()
            && ty.head.level_params.is_empty()
            && is_set(ty.head.ty)
            && (ty.num_params, ty.num_indices, ty.num_nested) == (0, 0, 0)
            && ty.is_rec == is_rec
            && !ty.is_reflexive
            && !ty.is_unsafe
            && ty.all.is_empty(),
    )
}

/// What is stored about an inductive type that has a pin.
pub(crate) fn is_known_form(block: &InductiveBlock) -> bool {
    block.recursors.is_empty()
        && (block.types.iter())
            .all(|ty| ty.num_nested == 0 && !ty.is_rec && !ty.is_reflexive && ty.all.is_empty())
}
