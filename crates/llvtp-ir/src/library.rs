use std::collections::HashMap;
use std::sync::Arc;

use crate::decl::Decl;
use crate::digest::{Dep, Digest, ModuleDigests, declarations_digest};
use crate::error::IrError;
use crate::layout::len32;
use crate::limits::{Limits, within, work_within};
use crate::module::{DeclKey, Module};
use crate::term::{DeclId, LinkedId};

/// In ascending order. Declarations that depend on the same axioms mostly share it.
type AxiomSet = Arc<[LinkedId]>;

#[derive(Debug, Clone, PartialEq, Eq)]
struct Linked {
    key: DeclKey,
    interface: Digest,
    /// Axioms the declaration depends on.
    axioms: AxiomSet,
}

/// What is known about the declarations of all modules linked so far.
///
/// Terms are not kept, so this grows with the number of constants only. A
/// module can be dropped once it has been linked.
#[derive(Debug, Clone, Default)]
pub struct Library {
    theory: Option<(String, u32)>,
    decls: Vec<Linked>,
    constants: HashMap<Digest, LinkedId>,
    /// Size of all different axiom sets, and of what reports say about axioms, in bytes.
    axiom_bytes: u64,
    /// See [`set_attached`](Self::set_attached).
    attached: u64,
    /// Work for all modules, and entries in their tables; see [`Limits::extra_work`].
    work: u64,
    entries: u64,
    open: bool,
    missing: usize,
}

/// A state of a [`Library`].
#[derive(Debug, Clone)]
pub struct Mark {
    theory: Option<(String, u32)>,
    len: usize,
    /// Allocated entries of the two tables.
    capacity: (usize, usize),
    axiom_bytes: u64,
    work: (u64, u64),
    missing: usize,
}

/// How often the name of an axiom is in memory when a check is reported: in the audit,
/// in what checkers are told, in the certificate and in its text.
const NAME_COPIES: u64 = 4;

/// Approximate size of a set that is not shared, in bytes.
fn set_bytes(set: &[LinkedId]) -> u64 {
    // The reference counts and what an allocation costs.
    size_of_val(set) as u64 + 32
}

/// Keep one copy of each allocation and return the first largest set in
/// dependency order. Which allocation we reuse affects the work of later
/// declarations, so break ties before sorting by address.
fn dedup_sets<'a>(sets: &mut Vec<&'a AxiomSet>) -> Option<&'a AxiomSet> {
    let largest = sets.iter().copied().rev().max_by_key(|set| set.len());
    sets.sort_unstable_by_key(|set| Arc::as_ptr(set).addr());
    sets.dedup_by(|one, other| Arc::ptr_eq(one, other));
    largest
}

impl Library {
    pub fn new() -> Self {
        Self::default()
    }

    /// A library for looking at modules whose imports are not at hand. Missing
    /// imports are counted instead of refused, and axiom sets are incomplete.
    /// Never check proofs with it.
    pub fn open() -> Self {
        Self { open: true, ..Self::default() }
    }

    /// Imports that were not found. Always zero unless the library is
    /// [`open`](Self::open).
    pub fn missing(&self) -> usize {
        self.missing
    }

    /// Number of declarations.
    pub fn len(&self) -> usize {
        self.decls.len()
    }

    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    pub fn constant_count(&self) -> usize {
        self.constants.len()
    }

    /// Finds the declaration that introduces a constant, given the digest of
    /// the constant's name.
    pub fn find(&self, constant: &Digest) -> Option<LinkedId> {
        self.constants.get(constant).copied()
    }

    pub fn key(&self, id: LinkedId) -> &DeclKey {
        &self.decls[id.index()].key
    }

    /// See [`ModuleDigests::interface`].
    pub fn interface(&self, id: LinkedId) -> &Digest {
        &self.decls[id.index()].interface
    }

    /// The axioms that `id` depends on, directly or not. An axiom depends on
    /// itself.
    pub fn axioms(&self, id: LinkedId) -> &[LinkedId] {
        &self.decls[id.index()].axioms
    }

    /// Digest of the declarations from number `from` on, in order. It is the
    /// module digest that they would have as a single module, however they are
    /// divided.
    pub fn digest(&self, from: usize) -> Digest {
        let (theory, revision) =
            self.theory.as_ref().map_or(("", 0), |(theory, revision)| (theory, *revision));
        let closures = self.decls[from..].iter().map(|decl| &decl.key.closure);
        declarations_digest(theory, revision, closures)
    }

    /// Approximate memory in use, in bytes.
    pub fn memory(&self) -> u64 {
        // A hash table has at least 8 slots for 7 entries.
        let slot = size_of::<(Digest, LinkedId)>() + 1;
        let constants = self.constants.capacity() * slot * 8 / 7;
        (constants + self.decls.capacity() * size_of::<Linked>()) as u64
            + self.axiom_bytes
            + self.attached
    }

    /// Says how much memory something else holds for the modules so far, such as an audit.
    /// It counts like the library's own when the next one is linked.
    pub fn set_attached(&mut self, bytes: u64) {
        self.attached = bytes;
    }

    /// Adds a module. Its imports must be declared by modules added before,
    /// with the digests that the module expects, and its constants must be new.
    /// Returns the number of its first declaration. On failure nothing changes.
    pub fn link(
        &mut self,
        module: &Module,
        digests: &ModuleDigests,
        limits: &Limits,
    ) -> Result<LinkedId, IrError> {
        let meta = module.meta();
        if let Some((theory, revision)) = &self.theory
            && (*theory != meta.theory || *revision != meta.theory_revision)
        {
            return Err(IrError::MixedTheories {
                expected: format!("{theory} {revision}"),
                found: format!("{} {}", meta.theory, meta.theory_revision),
            });
        }
        let first = self.decls.len();
        let count = (self.constants.len() + module.constant_count()) as u64;
        within("declared constants", count, limits.decls.into())?;

        let mut imports = Vec::with_capacity(module.imports().len());
        for import in module.imports() {
            import.check_length(limits)?;
            let found = self.find(&import.key.name);
            for &constant in &import.constants {
                let wrong = || IrError::ImportMismatch { constant: module.short_name(constant) };
                if found.is_some_and(|id| *self.key(id) != import.key) {
                    return Err(wrong());
                }
                let declared = self.find(digests.name(constant));
                if declared != found {
                    return Err(wrong());
                }
                if found.is_none() && !self.open {
                    let constant = module.short_name(constant);
                    return Err(IrError::MissingImport { constant });
                }
            }
            imports.push(found);
        }

        let mut added = Vec::with_capacity(module.constant_count());
        for id in module.decl_ids() {
            let linked = LinkedId(len32(first + id.index()));
            for head in module.decl(id).heads() {
                let name = *digests.name(head.name);
                if self.constants.contains_key(&name) {
                    let constant = module.short_name(head.name);
                    return Err(IrError::DuplicateConstant { constant });
                }
                added.push((name, linked));
            }
        }
        let entries = self.entries + module.entries();
        let (axioms, work, axiom_bytes) =
            self.axiom_sets(module, digests, &imports, entries, limits)?;

        self.theory.get_or_insert_with(|| (meta.theory.clone(), meta.theory_revision));
        self.missing += imports.iter().filter(|import| import.is_none()).count();
        self.axiom_bytes += axiom_bytes;
        (self.work, self.entries) = (work, entries);
        self.constants.extend(added);
        self.decls.extend(module.decl_ids().zip(axioms).map(|(id, axioms)| Linked {
            key: DeclKey {
                name: *digests.name(module.decl(id).name()),
                closure: digests.decl(id).closure,
                semantic_closure: digests.decl(id).semantic_closure,
            },
            interface: *digests.interface(id),
            axioms,
        }));
        Ok(LinkedId(len32(first)))
    }

    /// The axioms that each declaration depends on, the work for all modules so far, and
    /// the size of the sets that are new.
    fn axiom_sets(
        &self,
        module: &Module,
        digests: &ModuleDigests,
        imports: &[Option<LinkedId>],
        entries: u64,
        limits: &Limits,
    ) -> Result<(Vec<AxiomSet>, u64, u64), IrError> {
        let first = self.decls.len();
        let empty: AxiomSet = Arc::new([]);
        let mut work = self.work + digests.work;
        work_within(work, entries, limits)?;
        let mut bytes = digests.axiom_names * NAME_COPIES;
        within("memory", self.memory() + bytes, limits.memory)?;
        let mut out: Vec<AxiomSet> = Vec::with_capacity(module.decls().len());
        for id in module.decl_ids() {
            let mut sets: Vec<&AxiomSet> = Vec::new();
            for dep in digests.deps(id) {
                let other = match *dep {
                    Dep::Local(id) => &out[id.index()],
                    Dep::Import(id) => match imports[id.index()] {
                        Some(id) => &self.decls[id.index()].axioms,
                        None => continue,
                    },
                };
                if !other.is_empty() {
                    sets.push(other);
                }
            }
            let largest = dedup_sets(&mut sets).unwrap_or(&empty);
            let is_axiom = matches!(module.decl(id), Decl::Axiom { .. });
            let mut union = Vec::new();
            if sets.len() > 1 || is_axiom {
                let total: u64 = sets.iter().map(|set| set.len() as u64).sum();
                work += total * u64::from(sets.len().max(1).ilog2() + 1);
                work_within(work, entries, limits)?;
                sets.iter().for_each(|set| union.extend_from_slice(set));
                // This merges parts that are already in order.
                union.sort();
                union.dedup();
                if is_axiom {
                    // Dependencies come first, so `id` is the largest element.
                    union.push(LinkedId(len32(first + id.index())));
                }
            }
            let set = if union.len() <= largest.len() {
                Arc::clone(largest)
            } else {
                bytes += set_bytes(&union);
                within("memory", self.memory() + bytes, limits.memory)?;
                union.into()
            };
            out.push(set);
        }
        Ok((out, work, bytes))
    }

    /// The present state, to return to with [`rollback`](Self::rollback).
    pub fn mark(&self) -> Mark {
        Mark {
            theory: self.theory.clone(),
            len: self.decls.len(),
            capacity: (self.decls.capacity(), self.constants.capacity()),
            axiom_bytes: self.axiom_bytes,
            work: (self.work, self.entries),
            missing: self.missing,
        }
    }

    /// Forgets all modules that were linked since, and gives back their memory. A
    /// module without declarations counts as well, because it decides which theory
    /// the others must have.
    pub fn rollback(&mut self, mark: Mark) {
        self.decls.truncate(mark.len);
        self.decls.shrink_to(mark.capacity.0);
        self.constants.retain(|_, id| id.index() < mark.len);
        self.constants.shrink_to(mark.capacity.1);
        self.axiom_bytes = mark.axiom_bytes;
        (self.work, self.entries) = mark.work;
        self.theory = mark.theory;
        self.missing = mark.missing;
    }
}

impl LinkedId {
    /// The number of a declaration of the module whose first one is `self`.
    pub fn offset(self, id: DeclId) -> Self {
        Self(self.0 + id.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_largest_set_wins_in_either_allocation_order() {
        let a: AxiomSet = Arc::new([LinkedId(0)]);
        let x: AxiomSet = Arc::new([LinkedId(0), LinkedId(1)]);
        let y: AxiomSet = Arc::new([LinkedId(0), LinkedId(1)]);
        for (first, second) in [(&x, &y), (&y, &x)] {
            let mut sets = vec![&a, first, first, second];
            assert!(Arc::ptr_eq(dedup_sets(&mut sets).unwrap(), first));
            assert_eq!(sets.len(), 3);
        }
    }
}
