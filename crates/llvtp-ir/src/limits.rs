use crate::IrError;

/// Resource limits, checked before the corresponding allocation. Exceeding one
/// is an error, never a truncation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Limits {
    /// Size of a whole container, in bytes.
    pub container_bytes: u64,
    /// Total size of the string table, in bytes.
    pub string_bytes: u64,
    /// Entries in any one of the string, name and level tables.
    pub symbols: u32,
    /// Entries in the term table.
    pub exprs: u32,
    /// Declarations, and constants introduced by them.
    pub decls: u32,
    /// Elements of any single list, such as universe arguments.
    pub list_len: u32,
    /// Term nodes visited while computing dependency closures. Declarations
    /// share subterms, so this can exceed `exprs`.
    pub closure_work: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            container_bytes: 4 << 30,
            string_bytes: 1 << 30,
            symbols: 1 << 26,
            exprs: 1 << 28,
            decls: 1 << 24,
            list_len: 1 << 16,
            closure_work: 1 << 33,
        }
    }
}

pub(crate) fn within(what: &'static str, value: u64, limit: u64) -> Result<(), IrError> {
    if value > limit {
        return Err(IrError::Limit { what, limit });
    }
    Ok(())
}
