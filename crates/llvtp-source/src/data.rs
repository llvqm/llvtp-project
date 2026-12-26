//! Common to the two importers. The audit checks the form of each field and
//! the parameter list. Here we only need to know whether the type recurs.

use std::collections::HashSet;

use llvtp_ir::{Expr, ExprId, IrError, ModuleBuilder, NameId};

use crate::MAX_WORK;

/// Total constructor work for one export, including terms shared between blocks.
#[derive(Default)]
pub struct ConstructorScan {
    steps: usize,
}

impl ConstructorScan {
    /// Does a constructor have a field of this type, possibly applied to parameters?
    pub fn is_recursive(
        &mut self,
        builder: &ModuleBuilder,
        name: NameId,
        constructors: impl IntoIterator<Item = ExprId>,
    ) -> Result<bool, IrError> {
        // Each Pi suffix and each applied field type has the same answer whenever
        // we see it again in this block. A positive answer already ended the scan.
        let mut suffixes = HashSet::new();
        let mut fields = HashSet::new();
        for mut rest in constructors {
            while let Expr::Pi { mut ty, body, .. } = builder.get(rest) {
                if !suffixes.insert(rest) {
                    break;
                }
                self.step()?;
                loop {
                    self.step()?;
                    match builder.get(ty) {
                        Expr::App(head, _) if fields.insert(ty) => ty = head,
                        Expr::Const(other, _) if other == name => return Ok(true),
                        _ => break,
                    }
                }
                rest = body;
            }
        }
        Ok(false)
    }

    fn step(&mut self) -> Result<(), IrError> {
        self.steps += 1;
        if self.steps > MAX_WORK {
            return Err(IrError::Limit {
                what: "work reading constructor types",
                limit: MAX_WORK as u64,
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use llvtp_ir::{BinderInfo, Limits, Name};

    #[test]
    fn constructors_share_the_traversal_of_their_types() {
        let mut builder = ModuleBuilder::new(Limits::default());
        let part = builder.string("T").unwrap();
        let name = builder.name(Name::Str(NameId::ANONYMOUS, part)).unwrap();
        let levels = builder.levels(&[]).unwrap();
        let base = builder.expr(Expr::Const(name, levels)).unwrap();
        let field = builder.expr(Expr::BVar(0)).unwrap();
        let pi = |ty, body| Expr::Pi { name, info: BinderInfo::Default, ty, body };
        let mut ty = base;
        for _ in 0..128 {
            ty = builder.expr(pi(field, ty)).unwrap();
        }
        let mut scan = ConstructorScan::default();
        assert!(!scan.is_recursive(&builder, name, [ty; 256]).unwrap());
        assert_eq!(scan.steps, 256);
        let applied = builder.expr(Expr::App(base, field)).unwrap();
        let rec = builder.expr(pi(applied, ty)).unwrap();
        assert!(scan.is_recursive(&builder, name, [ty, rec]).unwrap());
        scan.steps = MAX_WORK;
        assert!(scan.is_recursive(&builder, name, [ty]).is_err());
    }
}
