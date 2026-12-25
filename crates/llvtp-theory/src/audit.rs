use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;

use llvtp_ir::{Decl, Digest, Expr, Module, ModuleDigests};

use crate::manifest::{Manifest, Role};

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
    /// Permitted axioms, or `None` for the theory's defaults.
    pub axioms: Option<Vec<PermittedAxiom>>,
    /// Constants that must be present and rest only on permitted axioms.
    pub required: Vec<String>,
}

/// How a module uses one of the axioms it declares.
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

/// What an audit found out about an acceptable module.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AuditReport {
    pub axioms: Vec<AxiomUse>,
    /// Built-in constants whose declarations match their pins.
    pub primitives: Vec<String>,
}

/// A reason to refuse a module before any checker sees it.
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
            Self::WrongTheory { found } => write!(f, "module belongs to theory `{found}`"),
            Self::UnknownRevision { number } => write!(f, "unknown theory revision {number}"),
            Self::ProducerMismatch { number } => {
                write!(f, "the producer does not define theory revision {number}")
            }
            Self::Empty => write!(f, "module declares nothing"),
            Self::ForeignTerm { kind } => write!(f, "the theory has no `{kind}` terms"),
            Self::ForeignDeclaration { name, kind } => {
                write!(f, "`{name}`: the theory has no `{kind}` declarations")
            }
            Self::Unsafe { name } => write!(f, "`{name}` is unsafe or partial"),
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

/// Checks everything that external checkers do not.
///
/// Checkers evaluate some constants, such as `Nat.add`, with built-in code
/// that they select by name, and they accept any axiom as given. A module that
/// redefines the former or misstates the latter can prove a contradiction and
/// still be accepted. All violations are returned, not just the first.
pub fn audit(
    manifest: &Manifest,
    module: &Module,
    digests: &ModuleDigests,
    options: &AuditOptions,
) -> Result<AuditReport, Vec<Violation>> {
    let meta = module.meta();
    if meta.theory != manifest.theory {
        return Err(vec![Violation::WrongTheory { found: meta.theory.clone() }]);
    }
    let number = meta.theory_revision;
    if manifest.revision(number).is_none() {
        return Err(vec![Violation::UnknownRevision { number }]);
    }

    let mut violations = Vec::new();
    let claimed =
        manifest.revision_of(&meta.producer_name, &meta.producer_version, &meta.producer_commit);
    if claimed.is_none_or(|revision| revision.number != number) {
        violations.push(Violation::ProducerMismatch { number });
    }
    if module.decls().is_empty() {
        violations.push(Violation::Empty);
    }

    let kinds: BTreeSet<&str> = module.exprs().iter().map(|&expr| term_kind(expr)).collect();
    for kind in kinds {
        if !manifest.terms.iter().any(|known| known == kind) {
            violations.push(Violation::ForeignTerm { kind });
        }
    }
    for decl in module.decls() {
        let name = || module.display_name(decl.name());
        if !manifest.declarations.iter().any(|known| known == decl.kind()) {
            violations.push(Violation::ForeignDeclaration { name: name(), kind: decl.kind() });
        }
        if decl.is_unsafe() {
            violations.push(Violation::Unsafe { name: name() });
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
    let mut report = AuditReport::default();
    for (name, (found, matches)) in primitives {
        if matches {
            report.primitives.push(name.to_owned());
        } else {
            violations.push(Violation::Primitive { name: name.to_owned(), found });
        }
    }

    let defaults = || {
        let permit = |name: &String| PermittedAxiom { name: name.clone(), digest: None };
        manifest.default_axioms.iter().map(permit).collect()
    };
    let permitted = options.axioms.clone().unwrap_or_else(defaults);
    let mut allowed = HashSet::new();
    let mut uses = BTreeMap::new();
    for id in module.decl_ids() {
        let decl = module.decl(id);
        let Decl::Axiom { .. } = decl else { continue };
        let name = module.display_name(decl.name());
        let digest = digests.decl(id).semantic_closure;
        let entry = permitted.iter().find(|entry| entry.name == name);
        let expected: Vec<Digest> = match entry.and_then(|entry| entry.digest) {
            Some(digest) => vec![digest],
            None => (manifest.pins(Role::Axiom, number))
                .filter(|pin| pin.name == name)
                .map(|pin| pin.digest)
                .collect(),
        };
        let pinned = !expected.is_empty();
        let matches = !pinned || expected.contains(&digest);
        if entry.is_some() && !matches {
            violations.push(Violation::AxiomStatement { name: name.clone(), found: digest });
        }
        let permitted = entry.is_some() && matches;
        if permitted {
            allowed.insert(id);
        }
        uses.insert(id, AxiomUse { name, digest, dependents: 0, permitted, pinned });
    }

    let mut reported = HashSet::new();
    for id in module.decl_ids() {
        for axiom in digests.axioms(id) {
            if *axiom == id {
                continue;
            }
            let axiom_use = uses.get_mut(axiom).expect("axiom sets contain only axioms");
            axiom_use.dependents += 1;
            if !allowed.contains(axiom) && reported.insert(*axiom) {
                violations.push(Violation::Axiom {
                    name: axiom_use.name.clone(),
                    used_by: module.display_name(module.decl(id).name()),
                });
            }
        }
    }
    for name in &options.required {
        let Some(id) = index.find(name) else {
            violations.push(Violation::Missing { name: name.clone() });
            continue;
        };
        // An axiom nobody uses is harmless, but it is not a proof either.
        if uses.contains_key(&id) && !allowed.contains(&id) {
            violations.push(Violation::Axiom { name: name.clone(), used_by: name.clone() });
        }
    }

    if !violations.is_empty() {
        return Err(violations);
    }
    report.axioms = uses.into_values().collect();
    Ok(report)
}
