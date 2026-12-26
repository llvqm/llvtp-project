use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;

use llvtp_ir::{Decl, Digest, Expr, Library, LinkedId, Module, ModuleDigests, printable, shorten};

use crate::inductive;
use crate::manifest::{Manifest, Role};
use crate::{agda, rocq};

/// An axiom that a check may rest on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermittedAxiom {
    pub name: String,
    /// The semantic closure digest the axiom must have. Without one, the
    /// theory's pins decide; an axiom with neither is permitted by name alone.
    pub digest: Option<Digest>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AuditOptions {
    /// Permitted axioms, or `None` for the theory's defaults. If a name occurs
    /// more than once, the order makes no difference: the axiom must have every
    /// digest that is given, so two different ones permit nothing.
    pub axioms: Option<Vec<PermittedAxiom>>,
    /// Constants that must be present and rest only on permitted axioms.
    pub required: Vec<String>,
}

/// How declarations use one of the axioms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxiomUse {
    pub name: String,
    /// Semantic closure digest, which identifies the axiom's full statement.
    pub digest: Digest,
    /// Number of other declarations that depend on the axiom.
    pub dependents: usize,
    pub permitted: bool,
    /// Whether the statement was compared with a digest.
    pub pinned: bool,
}

/// What an audit found out about acceptable modules.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AuditReport {
    pub axioms: Vec<AxiomUse>,
    /// Built-in constants whose declarations match their pins.
    pub primitives: Vec<String>,
}

/// A reason to refuse modules before any checker sees them.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Violation {
    WrongTheory {
        found: String,
    },
    UnknownRevision {
        number: u32,
    },
    /// The claimed producer is not the one that defines the claimed revision.
    ProducerMismatch {
        number: u32,
    },
    Empty,
    ForeignTerm {
        kind: &'static str,
    },
    ForeignDeclaration {
        name: String,
        kind: &'static str,
    },
    Unsafe {
        name: String,
    },
    /// What is stored about an inductive type does not fit its constructors
    /// and recursor.
    InductiveData {
        name: String,
    },
    /// A declaration does not have the form that the theory requires.
    Malformed {
        name: String,
    },
    /// An inductive type that is neither plain data nor in the checker's library. Only
    /// the profiles for Rocq and Agda have this restriction.
    UnknownInductive {
        name: String,
    },
    /// A built-in constant is not what checkers assume it to be.
    Primitive {
        name: String,
        found: Digest,
    },
    /// A declaration depends on an axiom that is not permitted.
    Axiom {
        name: String,
        used_by: String,
    },
    /// An axiom has a permitted name but another statement.
    AxiomStatement {
        name: String,
        found: Digest,
    },
    /// A required constant is absent.
    Missing {
        name: String,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongTheory { found } => {
                write!(f, "module belongs to theory `{}`", printable(&shorten(found)))
            }
            Self::UnknownRevision { number } => write!(f, "unknown theory revision {number}"),
            Self::ProducerMismatch { number } => {
                write!(f, "the producer does not implement theory revision {number}")
            }
            Self::Empty => write!(f, "nothing is declared"),
            Self::ForeignTerm { kind } => write!(f, "the theory has no `{kind}` terms"),
            Self::ForeignDeclaration { name, kind } => {
                write!(f, "`{name}`: the theory has no `{kind}` declarations")
            }
            Self::Unsafe { name } => write!(f, "`{name}` is unsafe or partial"),
            Self::InductiveData { name } => {
                write!(f, "what is stored about the type `{name}` does not fit its declaration")
            }
            Self::Malformed { name } => {
                write!(f, "`{name}` does not have the form that the theory requires")
            }
            Self::UnknownInductive { name } => {
                write!(f, "the inductive type `{name}` is not supported yet")
            }
            Self::Primitive { name, found } => {
                write!(f, "`{name}` is built into checkers but is not the standard one ({found})")
            }
            Self::Axiom { name, used_by } => {
                write!(f, "`{used_by}` depends on `{name}`, which is not a permitted axiom")
            }
            Self::AxiomStatement { name, found } => {
                write!(f, "axiom `{name}` does not have the expected statement ({found})")
            }
            Self::Missing { name } => write!(f, "required constant `{name}` is not declared"),
        }
    }
}

fn term_kind(expr: Expr) -> &'static str {
    match expr {
        Expr::BVar(_) => "bvar",
        Expr::Sort(_) => "sort",
        Expr::Const(..) => "const",
        Expr::App(..) => "app",
        Expr::Lam { .. } => "lam",
        Expr::Pi { .. } => "pi",
        Expr::Let { .. } => "let",
        Expr::NatLit(_) => "nat_lit",
        Expr::StrLit(_) => "str_lit",
        Expr::Proj { .. } => "proj",
        Expr::Ext(_) => "ext",
    }
}

/// The axioms that a declaration depends on, without itself.
fn others(library: &Library, id: LinkedId, is_axiom: bool) -> &[LinkedId] {
    let axioms = library.axioms(id);
    // The set of an axiom is its own and contains it as the last.
    if is_axiom { &axioms[..axioms.len() - 1] } else { axioms }
}

/// Violations beyond this many are counted as one.
const MAX_VIOLATIONS: usize = 1000;

/// Checks everything that external checkers do not.
///
/// Checkers evaluate some constants, such as `Nat.add`, with built-in code
/// that they select by name, and they accept any axiom as given. A module that
/// redefines the former or misstates the latter can prove a contradiction and
/// still be accepted.
///
/// Modules are looked at one by one, after they have been linked, so what is
/// said about a declaration takes everything it imports into account.
#[derive(Debug)]
pub struct Auditor<'a> {
    manifest: &'a Manifest,
    options: &'a AuditOptions,
    /// Permitted axioms with the digests that are given for them.
    permitted: HashMap<String, Vec<Digest>>,
    violations: Vec<Violation>,
    /// The theory is not the manifest's, so nothing else can be judged.
    foreign: bool,
    empty: bool,
    primitives: BTreeSet<String>,
    constructors: inductive::Constructors,
    uses: BTreeMap<LinkedId, AxiomUse>,
    /// Axioms that are not permitted and that nothing depends on so far.
    unreported: HashSet<LinkedId>,
    /// All different sets of axioms that declarations depend on, by their place in the
    /// library: the first declaration that has it, whether that is an axiom, and how
    /// many have it.
    sets: HashMap<*const [LinkedId], (LinkedId, bool, usize)>,
    required: Vec<Option<LinkedId>>,
}

impl<'a> Auditor<'a> {
    pub fn new(manifest: &'a Manifest, options: &'a AuditOptions) -> Self {
        let entries = options.axioms.clone();
        let entries = entries.unwrap_or_else(|| manifest.permitted_by_default().collect());
        let mut permitted: HashMap<String, Vec<Digest>> = HashMap::new();
        for PermittedAxiom { name, digest } in entries {
            permitted.entry(name).or_default().extend(digest);
        }
        Self {
            manifest,
            options,
            permitted,
            violations: Vec::new(),
            foreign: false,
            empty: true,
            primitives: BTreeSet::new(),
            constructors: inductive::Constructors::default(),
            uses: BTreeMap::new(),
            unreported: HashSet::new(),
            sets: HashMap::new(),
            required: vec![None; options.required.len()],
        }
    }

    /// Whether no violation has been found yet.
    pub fn is_clean(&self) -> bool {
        self.violations.is_empty()
    }

    /// Approximate memory that is held between modules, in bytes, without the names of
    /// axioms. The library counts those.
    pub fn memory(&self) -> u64 {
        let set = size_of::<(*const [LinkedId], (LinkedId, bool, usize))>() + 1;
        self.constructors.memory() + (self.sets.capacity() * set) as u64
    }

    fn violation(&mut self, violation: impl FnOnce() -> Violation) {
        if self.violations.len() < MAX_VIOLATIONS {
            self.violations.push(violation());
        }
    }

    /// Looks at a module whose first declaration has number `first` in the
    /// library.
    pub fn module(
        &mut self,
        module: &Module,
        digests: &ModuleDigests,
        library: &Library,
        first: LinkedId,
    ) {
        let manifest = self.manifest;
        let meta = module.meta();
        let number = meta.theory_revision;
        if self.foreign {
            return;
        }
        if meta.theory != manifest.theory {
            self.foreign = true;
            return self.violation(|| Violation::WrongTheory { found: meta.theory.clone() });
        }
        if manifest.revision(number).is_none() {
            self.foreign = true;
            return self.violation(|| Violation::UnknownRevision { number });
        }
        if !manifest.knows(meta) {
            self.violation(|| Violation::ProducerMismatch { number });
        }
        self.empty &= module.decls().is_empty();

        let kinds: BTreeSet<&str> = module.exprs().iter().map(|&expr| term_kind(expr)).collect();
        for kind in kinds {
            if !manifest.terms.iter().any(|known| known == kind) {
                self.violation(|| Violation::ForeignTerm { kind });
            }
        }
        // What Lean stores about inductive types, others do not.
        let findings = match manifest.theory.as_str() {
            rocq::THEORY => Some(rocq::inspect(module)),
            agda::THEORY => Some(agda::inspect(module)),
            _ => None,
        };
        let has_types = module.decls().iter().any(|decl| matches!(decl, Decl::Inductive(_)));
        let mut types =
            (has_types && findings.is_none()).then(|| inductive::Inspected::new(module, digests));
        for (number, decl) in (1..).zip(module.decls()) {
            let name = || module.short_name(decl.name());
            if !manifest.declarations.iter().any(|known| known == decl.kind()) {
                self.violation(|| Violation::ForeignDeclaration {
                    name: name(),
                    kind: decl.kind(),
                });
            }
            if decl.is_unsafe() {
                self.violation(|| Violation::Unsafe { name: name() });
            }
            if let (Decl::Inductive(block), Some(types)) = (decl, &mut types)
                && !types.fits(number, block, &mut self.constructors)
            {
                self.violation(|| Violation::InductiveData { name: name() });
            }
        }

        if let Some(findings) = findings {
            for name in findings.malformed {
                self.violation(|| Violation::Malformed { name: module.short_name(name) });
            }
            let types = (module.decls().iter().zip(findings.data))
                .filter(|(decl, is_plain)| matches!(decl, Decl::Inductive(_)) && !is_plain);
            for (decl, _) in types {
                let name = module.short_name(decl.name());
                if !manifest.pins(Role::Primitive, number).any(|pin| pin.name == name) {
                    self.violation(|| Violation::UnknownInductive { name });
                }
            }
        }

        let index = module.name_index();
        let mut primitives: BTreeMap<&str, (Digest, bool)> = BTreeMap::new();
        for pin in manifest.pins(Role::Primitive, number) {
            if let Some(id) = index.find(&pin.name) {
                let found = digests.decl(id).semantic_closure;
                primitives.entry(&pin.name).or_insert((found, false)).1 |= found == pin.digest;
            }
        }
        for (name, (found, matches)) in primitives {
            if matches {
                self.primitives.insert(name.to_owned());
            } else {
                self.violation(|| Violation::Primitive { name: name.to_owned(), found });
            }
        }
        let options = self.options;
        for (name, place) in options.required.iter().zip(&mut self.required) {
            if let Some(id) = index.find(name) {
                *place = Some(first.offset(id));
            }
        }

        for id in module.decl_ids() {
            if let Decl::Axiom { .. } = module.decl(id) {
                let name = module.display_name(module.decl(id).name());
                self.axiom(name, digests.decl(id).semantic_closure, number, first.offset(id));
            }
        }
        // Many declarations of all modules share the same set. It is enough to look at it
        // once here and once at the end.
        for id in module.decl_ids() {
            let linked = first.offset(id);
            let is_axiom = matches!(module.decl(id), Decl::Axiom { .. });
            let others = others(library, linked, is_axiom);
            let set = self.sets.entry(std::ptr::from_ref(others));
            let count = &mut set.or_insert((linked, is_axiom, 0)).2;
            *count += 1;
            if *count > 1 {
                continue;
            }
            for &axiom in others {
                if self.unreported.remove(&axiom) {
                    let name = shorten(&self.uses[&axiom].name).into_owned();
                    let used_by = || module.short_name(module.decl(id).name());
                    self.violation(|| Violation::Axiom { name, used_by: used_by() });
                }
            }
        }
    }

    fn axiom(&mut self, name: String, digest: Digest, revision: u32, id: LinkedId) {
        let given = self.permitted.get(&name);
        let pins: Vec<Digest> = (self.manifest.pins(Role::Axiom, revision))
            .filter(|pin| pin.name == name)
            .map(|pin| pin.digest)
            .collect();
        let pinned = given.is_some_and(|given| !given.is_empty()) || !pins.is_empty();
        let matches = match given {
            Some(given) if !given.is_empty() => given.iter().all(|given| *given == digest),
            _ => pins.is_empty() || pins.contains(&digest),
        };
        let is_known = given.is_some();
        let permitted = is_known && matches;
        if is_known && !matches {
            self.violation(|| Violation::AxiomStatement { name: name.clone(), found: digest });
        }
        if !permitted {
            self.unreported.insert(id);
        }
        self.uses.insert(id, AxiomUse { name, digest, dependents: 0, permitted, pinned });
    }

    /// Concludes after the last module, with the library that has all of them. Returns all
    /// violations, not just the first.
    pub fn finish(mut self, library: &Library) -> Result<AuditReport, Vec<Violation>> {
        if self.foreign {
            return Err(self.violations);
        }
        if self.empty {
            self.violation(|| Violation::Empty);
        }
        let options = self.options;
        for (name, place) in options.required.iter().zip(std::mem::take(&mut self.required)) {
            match place {
                None => self.violation(|| Violation::Missing { name: name.clone() }),
                // An axiom nobody uses is harmless, but it is not a proof either.
                Some(id) if self.uses.get(&id).is_some_and(|axiom| !axiom.permitted) => {
                    self.violation(|| Violation::Axiom {
                        name: name.clone(),
                        used_by: name.clone(),
                    });
                }
                Some(_) => {}
            }
        }
        if !self.violations.is_empty() {
            return Err(self.violations);
        }
        for (first, is_axiom, count) in self.sets.into_values() {
            for axiom in others(library, first, is_axiom) {
                self.uses.entry(*axiom).and_modify(|axiom| axiom.dependents += count);
            }
        }
        Ok(AuditReport {
            axioms: self.uses.into_values().collect(),
            primitives: self.primitives.into_iter().collect(),
        })
    }
}
