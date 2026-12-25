use std::collections::HashMap;

use crate::builder::{Canonicalizer, ModuleBuilder};
use crate::error::IrError;
use crate::layout::len32;
use crate::module::{Meta, Module};
use crate::term::{Expr, ExprId, Level, NameId};

/// A single term outside of any declaration, for questions about terms. It has
/// no unbound variables. Whether its constants exist is not known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedTerm {
    tables: Module,
}

impl ClosedTerm {
    /// A module without declarations, whose tables have what the term consists
    /// of and nothing else.
    pub fn tables(&self) -> &Module {
        &self.tables
    }

    /// The term itself, which comes after all of its parts.
    pub fn root(&self) -> ExprId {
        ExprId(len32(self.tables.exprs().len() - 1))
    }

    /// The constants that the term mentions, each once.
    pub fn constants(&self) -> Vec<NameId> {
        let mut constants: Vec<NameId> = (self.tables.exprs().iter())
            .filter_map(|expr| match *expr {
                Expr::Const(name, _) | Expr::Proj { type_name: name, .. } => Some(name),
                _ => None,
            })
            .collect();
        constants.sort_unstable();
        constants.dedup();
        constants
    }

    /// The universe parameters that the term mentions, each once.
    pub fn level_params(&self) -> Vec<NameId> {
        (self.tables.levels().iter())
            .filter_map(|level| match *level {
                Level::Param(name) => Some(name),
                _ => None,
            })
            .collect()
    }
}

impl ModuleBuilder {
    /// Finishes with a term instead of declarations. `meta` says which theory
    /// it belongs to.
    pub fn finish_term(self, meta: Meta, term: ExprId) -> Result<ClosedTerm, IrError> {
        if self.loose(term)? > 0 {
            let detail = "it contains an unbound variable".to_owned();
            return Err(IrError::Invalid { what: "term", detail });
        }
        let old = self.into_tables();
        let mut canon = Canonicalizer::new(&old);
        canon.expr(term);
        let tables = Module {
            meta,
            tables: canon.into_tables(),
            decls: Vec::new(),
            constants: HashMap::new(),
            imports: Vec::new(),
            imported: HashMap::new(),
        };
        Ok(ClosedTerm { tables })
    }
}
