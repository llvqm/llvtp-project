//! The data types that the profiles for Rocq and Agda cover.

use std::collections::HashMap;

use llvtp_ir::{BinderInfo, Decl, Expr, ExprId, InductiveBlock, Module, NameId};

/// Limit of steps through a module, so that shared terms do not cause much work.
pub(crate) const MAX_STEPS: usize = 16 << 20;

/// What a profile says about the declarations of a module.
#[derive(Debug, Default)]
pub(crate) struct Findings {
    /// Those that do not have the form of the profile.
    pub malformed: Vec<NameId>,
    /// For each declaration, whether it is a plain data type.
    pub data: Vec<bool>,
}

/// A single type in Set, with uniform type parameters in Set and no indices.
/// A field is a parameter, the type itself, or an earlier such type. No
/// parameter may change under recursion. Rocq abstracts the parameters of
/// a constructor explicitly, Agda implicitly.
pub(crate) fn plain(
    module: &Module,
    is_set: impl Fn(ExprId) -> bool,
    ctor_param: BinderInfo,
) -> Vec<bool> {
    let mut check = Data {
        module,
        is_set,
        ctor_param,
        data: Vec::with_capacity(module.decls().len()),
        left: MAX_STEPS,
    };
    for decl in module.decls() {
        let fits = match decl {
            Decl::Inductive(block) => check.block(block).unwrap_or(false),
            _ => false,
        };
        check.data.push(fits);
    }
    check.data
}

struct Data<'a, F> {
    module: &'a Module,
    is_set: F,
    ctor_param: BinderInfo,
    data: Vec<bool>,
    left: usize,
}

impl<F: Fn(ExprId) -> bool> Data<'_, F> {
    fn expr(&mut self, id: ExprId) -> Option<Expr> {
        self.left = self.left.checked_sub(1)?;
        Some(self.module.expr(id))
    }

    fn parameters(&mut self, mut id: ExprId, count: u32, mode: BinderInfo) -> Option<ExprId> {
        for _ in 0..count {
            let Expr::Pi { info, ty, body, .. } = self.expr(id)? else { return None };
            if info != mode || !(self.is_set)(ty) {
                return None;
            }
            id = body;
        }
        Some(id)
    }

    /// True for the type being declared, false for another allowed field.
    /// Beneath f fields the parameters, from right to left, have indices
    /// f, f+1, ... . Requiring this order also rules out dependence on fields.
    fn argument(&mut self, mut id: ExprId, params: u32, fields: u32) -> Option<bool> {
        if let Expr::BVar(index) = self.expr(id)? {
            return (index.checked_sub(fields)? < params).then_some(false);
        }
        let mut count = 0;
        while let Expr::App(head, arg) = self.expr(id)? {
            if count == params || self.expr(arg)? != Expr::BVar(fields.checked_add(count)?) {
                return None;
            }
            count += 1;
            id = head;
        }
        let Expr::Const(name, levels) = self.expr(id)? else { return None };
        let at = self.module.declaring(name)?.index();
        let itself = at == self.data.len();
        let Decl::Inductive(block) = &self.module.decls()[at] else { return None };
        let [target] = &*block.types else { return None };
        let fits = (itself || self.data.get(at).copied().unwrap_or(false))
            && target.head.name == name
            && (count == 0 || count == params)
            && count == target.num_params
            && self.module.level_list(levels).is_empty();
        fits.then_some(itself)
    }

    fn block(&mut self, block: &InductiveBlock) -> Option<bool> {
        let [ty] = &*block.types else { return None };
        let params = ty.num_params;
        let result = self.parameters(ty.head.ty, params, BinderInfo::Default)?;
        if !(self.is_set)(result) {
            return None;
        }
        // Repeated constructor signatures need only be traversed once.
        let mut seen = HashMap::new();
        let mut is_rec = false;
        for (index, ctor) in (0..).zip(&block.ctors) {
            let fields = match seen.get(&ctor.head.ty) {
                Some(&fields) => fields,
                None => {
                    let mut rest = self.parameters(ctor.head.ty, params, self.ctor_param)?;
                    let mut fields = 0;
                    while let Expr::Pi { ty, body, info, .. } = self.expr(rest)? {
                        if info != BinderInfo::Default && info != self.ctor_param {
                            return None;
                        }
                        is_rec |= self.argument(ty, params, fields)?;
                        fields += 1;
                        rest = body;
                    }
                    if !self.argument(rest, params, fields)? {
                        return None;
                    }
                    seen.insert(ctor.head.ty, fields);
                    fields
                }
            };
            let fits = ctor.head.level_params.is_empty()
                && ctor.inductive == ty.head.name
                && (ctor.index, ctor.num_params, ctor.num_fields) == (index, params, fields)
                && !ctor.is_unsafe;
            if !fits {
                return None;
            }
        }
        let same = ty.ctors.iter().eq(block.ctors.iter().map(|ctor| &ctor.head.name));
        Some(
            same && block.recursors.is_empty()
                && ty.head.level_params.is_empty()
                && (ty.num_indices, ty.num_nested) == (0, 0)
                && ty.is_rec == is_rec
                && !ty.is_reflexive
                && !ty.is_unsafe
                && ty.all.is_empty(),
        )
    }
}

/// What is stored about an inductive type that has a pin.
pub(crate) fn is_known_form(block: &InductiveBlock) -> bool {
    block.recursors.is_empty()
        && (block.types.iter())
            .all(|ty| ty.num_nested == 0 && !ty.is_rec && !ty.is_reflexive && ty.all.is_empty())
}
