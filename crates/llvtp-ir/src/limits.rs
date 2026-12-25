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
    /// Work for digests and for finding out what declarations depend on, beyond what
    /// is allowed for each entry of the tables. It is counted in visits to a term, over
    /// all modules of a library. Declarations share subterms and names share strings, so
    /// the work can exceed their number. The default takes a few seconds. Mathlib needs
    /// none of it.
    pub extra_work: u64,
}

/// Work that is always allowed for each entry, so the time for reading modules is at
/// most proportional to their size. No module of Mathlib needs more than 14.
const WORK_PER_ENTRY: u64 = 64;

/// Checks the work for tables with so many entries.
pub(crate) fn work_within(work: u64, entries: u64, limits: &Limits) -> Result<(), IrError> {
    let limit = limits.extra_work.saturating_add(entries.saturating_mul(WORK_PER_ENTRY));
    within("work", work, limit)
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
            extra_work: 1 << 28,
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
