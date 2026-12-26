//! An application does not record which arguments are hidden. Follow the same
//! type in both directions, including aliases defined by a single equation
//! without arguments. Keep the reference to the alias itself in the IR.

use std::collections::HashMap;

use llvtp_ir::{BinderInfo, Expr, ExprId, IrError, NameId};
use llvtp_source::MAX_WORK;

#[derive(Debug, Default)]
pub(crate) struct Visibility {
    // Identifiers are local to a module.
    pub aliases: HashMap<NameId, ExprId>,
    work: usize,
    argument_bytes: u64,
}

impl Visibility {
    /// Include the visibility lists kept for known declarations. A short
    /// alias can stand for a type with many arguments.
    pub fn memory(&self) -> u64 {
        self.argument_bytes + (self.aliases.capacity() * size_of::<(NameId, ExprId)>()) as u64
    }

    pub fn arguments(
        &mut self,
        mut ty: ExprId,
        expr: impl Fn(ExprId) -> Expr,
    ) -> Result<Vec<bool>, IrError> {
        let mut hidden = Vec::new();
        let mut left = self.aliases.len();
        loop {
            self.work += 1;
            if self.work > MAX_WORK {
                return Err(IrError::Limit {
                    what: "work determining hidden arguments",
                    limit: MAX_WORK as u64,
                });
            }
            match expr(ty) {
                Expr::Pi { info, body, .. } => {
                    hidden.push(info == BinderInfo::Implicit);
                    ty = body;
                }
                Expr::Const(name, _) => {
                    let Some(&body) = self.aliases.get(&name) else { break };
                    // A recursive definition is not a transparent type alias.
                    left = left.checked_sub(1).ok_or_else(|| IrError::Invalid {
                        what: "type",
                        detail: "recursive type alias".into(),
                    })?;
                    ty = body;
                }
                _ => break,
            }
        }
        self.argument_bytes += hidden.capacity() as u64;
        Ok(hidden)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use llvtp_ir::{Limits, ModuleBuilder, Name};

    #[test]
    fn recursive_type_aliases_and_exhausted_budgets_are_errors() {
        let mut builder = ModuleBuilder::new(Limits::default());
        let part = builder.string("Alias").unwrap();
        let name = builder.name(Name::Str(NameId::ANONYMOUS, part)).unwrap();
        let levels = builder.levels(&[]).unwrap();
        let alias = builder.expr(Expr::Const(name, levels)).unwrap();
        let mut visibility = Visibility::default();
        visibility.aliases.insert(name, alias);
        let follow =
            |visibility: &mut Visibility| visibility.arguments(alias, |id| builder.get(id));
        assert!(matches!(follow(&mut visibility), Err(IrError::Invalid { .. })));
        visibility.aliases.clear();
        visibility.work = MAX_WORK - 1;
        assert_eq!(follow(&mut visibility).unwrap(), Vec::<bool>::new());
        assert!(matches!(follow(&mut visibility), Err(IrError::Limit { .. })));
    }
}
