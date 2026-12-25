use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::Arc;
use std::time::Duration;

use llvtp_ir::{ClosedTerm, Digest, IrError, ModuleDigests, printable_lines, shorten};
use llvtp_lean4_checker::{Loader, Options, Problem, Program};

use crate::backends::native::Native;
use crate::cert::CertifiedChecker;
use crate::check::{Outcome, Report, qualify};
use crate::env::{EnvError, Environment};
use crate::source::{LoadError, Modules};

/// Why a question about terms was not answered with yes.
#[derive(Debug)]
#[non_exhaustive]
pub enum TermError {
    /// The report is not one that accepts the modules as they are now.
    NotAccepted,
    /// The checker does not implement the theory revision of the modules, or
    /// is revoked for it.
    Unqualified {
        outcome: Outcome,
        reason: String,
    },
    /// The modules have no such constant.
    UnknownConstant {
        constant: String,
    },
    /// The term rests on an axiom that the report does not permit.
    Axiom {
        constant: String,
        axiom: String,
    },
    /// The answer is no.
    Wrong(String),
    /// Nothing is known, because something ran out.
    Unfinished(String),
    Environment(EnvError),
}

impl fmt::Display for TermError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotAccepted => write!(f, "the report does not accept the modules as they are"),
            Self::UnknownConstant { constant } => write!(f, "`{constant}` is not declared"),
            Self::Axiom { constant, axiom } if constant == axiom => {
                write!(f, "`{axiom}` is not a permitted axiom")
            }
            Self::Axiom { constant, axiom } => {
                write!(f, "`{constant}` depends on `{axiom}`, which is not a permitted axiom")
            }
            Self::Unqualified { reason, .. } | Self::Wrong(reason) | Self::Unfinished(reason) => {
                write!(f, "{}", printable_lines(reason))
            }
            Self::Environment(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for TermError {}

impl From<EnvError> for TermError {
    fn from(error: EnvError) -> Self {
        Self::Environment(error)
    }
}

impl From<LoadError> for TermError {
    fn from(error: LoadError) -> Self {
        Self::Environment(error.into())
    }
}

impl From<IrError> for TermError {
    fn from(error: IrError) -> Self {
        LoadError::Ir(error).into()
    }
}

impl From<Problem> for TermError {
    fn from(problem: Problem) -> Self {
        match problem {
            Problem::Wrong(reason) => Self::Wrong(reason),
            Problem::Unfinished(reason) => Self::Unfinished(reason),
        }
    }
}

type Result<T, E = TermError> = std::result::Result<T, E>;

/// Questions about single terms that use the constants of the modules.
///
/// Only LLVTP's own checker can answer them. It takes the modules for granted,
/// so every question needs the report of a check that has accepted them, by
/// whatever checkers. The report also says which axioms a term may rest on.
///
/// The first question reads all modules, and later ones use what it has read.
/// It is forgotten when modules are loaded or checked.
impl Environment {
    /// Checks a term and returns its type. Of several types that are equal by
    /// definition it can be any. Names of bound variables are lost.
    pub fn check_type(
        &self,
        report: &Report,
        term: &ClosedTerm,
        timeout: Duration,
    ) -> Result<ClosedTerm> {
        let (program, options) = self.prepare(report, [term], timeout)?;
        Ok(program.type_of(term, &options)?)
    }

    /// Whether `statement` is a proposition and `proof` proves it.
    pub fn check_proof(
        &self,
        report: &Report,
        statement: &ClosedTerm,
        proof: &ClosedTerm,
        timeout: Duration,
    ) -> Result<()> {
        let (program, options) = self.prepare(report, [statement, proof], timeout)?;
        Ok(program.proves(proof, statement, &options)?)
    }

    /// Whether two terms have the same type and are equal by definition.
    pub fn check_defeq(
        &self,
        report: &Report,
        left: &ClosedTerm,
        right: &ClosedTerm,
        timeout: Duration,
    ) -> Result<()> {
        let (program, options) = self.prepare(report, [left, right], timeout)?;
        Ok(program.are_equal(left, right, &options)?)
    }

    fn prepare<const N: usize>(
        &self,
        report: &Report,
        terms: [&ClosedTerm; N],
        timeout: Duration,
    ) -> Result<(Arc<Program>, Options)> {
        let meta = self.meta().ok_or(EnvError::NothingLoaded)?;
        let library = self.library();
        if report.outcome != Outcome::Accepted || report.module != library.digest(0) {
            return Err(TermError::NotAccepted);
        }
        let revision = meta.theory_revision;
        let qualified = qualify(self.manifest(), revision, &Native).and_then(|checker| {
            if checker.implements(self.manifest(), revision) {
                return Ok(());
            }
            let CertifiedChecker { id, version, .. } = checker;
            let reason = format!("{id} {version} does not implement revision {revision}");
            Err((Outcome::Unsupported, reason))
        });
        qualified.map_err(|(outcome, reason)| TermError::Unqualified { outcome, reason })?;

        let axioms: HashMap<Digest, _> = (report.audit.iter())
            .flat_map(|audit| &audit.axioms)
            .map(|axiom| (axiom.digest, axiom))
            .collect();
        for term in terms {
            let tables = term.tables();
            let own = tables.meta();
            if (&own.theory, own.theory_revision) != (&meta.theory, revision) {
                return Err(IrError::MixedTheories {
                    expected: format!("{} {revision}", meta.theory),
                    found: format!("{} {}", own.theory, own.theory_revision),
                }
                .into());
            }
            let digests = ModuleDigests::compute(tables, &self.options().limits)?;
            let mut seen = HashSet::new();
            for name in term.constants() {
                let constant = || tables.short_name(name);
                let Some(found) = library.find(digests.name(name)) else {
                    return Err(TermError::UnknownConstant { constant: constant() });
                };
                // Many constants share the same set of axioms.
                let axioms_of = library.axioms(found);
                if !seen.insert(std::ptr::from_ref(axioms_of)) {
                    continue;
                }
                for &axiom in axioms_of {
                    let used = axioms.get(&library.key(axiom).semantic_closure);
                    if !used.is_some_and(|used| used.permitted) {
                        let axiom = used.map_or("an unknown axiom", |used| &used.name);
                        let axiom = shorten(axiom).into_owned();
                        return Err(TermError::Axiom { constant: constant(), axiom });
                    }
                }
            }
        }
        let options = Options { timeout: Some(timeout), ..Options::new(revision) };
        Ok((self.program()?, options))
    }
}

/// Reads all modules for the checker.
pub(crate) fn load_program(
    modules: &mut dyn Modules,
    limits: &llvtp_ir::Limits,
    library_memory: u64,
) -> Result<Program, LoadError> {
    let mut library = llvtp_ir::Library::new();
    // The number of terms is limited in each module, and all together by the
    // memory that they need.
    let mut loader = Loader::new(usize::MAX);
    while let Some(loaded) = modules.next_module(&mut library)? {
        loader.add(&loaded.module).map_err(|error| LoadError::TooLarge(error.0))?;
        let held = library_memory + library.memory() + modules.memory();
        if held + loaded.module.memory() + loader.memory() > limits.memory {
            return Err(IrError::Limit { what: "memory", limit: limits.memory }.into());
        }
    }
    Ok(loader.into())
}
