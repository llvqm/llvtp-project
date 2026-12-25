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
    /// Approximate memory for everything held at one time, in bytes. It is
    /// estimated from entry counts rather than measured, and checked before
    /// tables are built.
    pub memory: u64,
    /// Work for finding out what the declarations of a module depend on, counted
    /// in visits to a term. Declarations share subterms, so this can exceed `exprs`.
    /// The default takes about ten seconds. All of Mathlib as one module would need
    /// less than half of it.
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
            memory: 1 << 30,
            closure_work: 1 << 31,
        }
    }
}

/// Peak memory for building a module, bringing it into canonical form and
/// computing its digests. Hash tables and vectors are counted at the size they
/// have just after growing.
pub(crate) fn module_memory(terms: u64, symbols: u64, decls: u64, bytes: u64) -> u64 {
    [(terms, 160), (symbols, 150), (decls, 600), (bytes, 1)]
        .iter()
        .fold(0, |sum: u64, &(count, size)| sum.saturating_add(count.saturating_mul(size)))
}

pub(crate) fn within(what: &'static str, value: u64, limit: u64) -> Result<(), IrError> {
    if value > limit {
        return Err(IrError::Limit { what, limit });
    }
    Ok(())
}
