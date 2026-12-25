use std::fmt;
use std::str::FromStr;

use llvtp_ir::{Digest, Library, Meta, printable};
use llvtp_theory::{AuditOptions, AuditReport, Auditor, Manifest, PermittedAxiom, Violation};

use crate::source::{LoadError, Loaded, Modules};

/// A checker, and the theory revision it implements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertifiedChecker {
    pub id: String,
    pub version: String,
    pub revision: u32,
}

impl CertifiedChecker {
    /// Whether its answer can stand alone for a revision.
    pub(crate) fn implements(&self, manifest: &Manifest, revision: u32) -> bool {
        self.revision == revision
            && manifest
                .checker(&self.id, &self.version, revision)
                .is_some_and(|checker| checker.gaps.is_empty())
    }

    /// Why its answer cannot stand alone for a revision that it does not
    /// [implement](Self::implements).
    pub(crate) fn shortcoming(&self, manifest: &Manifest, revision: u32) -> String {
        let Self { id, version, revision: followed } = self;
        let gaps =
            manifest.checker(id, version, *followed).map(|checker| checker.gaps.join(" and "));
        let gaps = gaps.filter(|gaps| !gaps.is_empty());
        let other = format!("{id} {version} follows {} revision {followed}", manifest.theory);
        match (*followed == revision, gaps) {
            (true, gaps) => {
                let gaps = gaps.unwrap_or_default();
                format!("{id} {version} is not enough alone, as it accepts {gaps}")
            }
            (false, None) => format!("{other}, not {revision}"),
            (false, Some(gaps)) => format!("{other}, not {revision}, and accepts {gaps}"),
        }
    }
}

/// A record that some declarations were accepted.
///
/// A certificate is a claim by whoever wrote it. It is not signed and contains
/// no proof, so it can save work only where its origin is trusted. Its text has
/// no date or host, so equal checks give equal certificates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Certificate {
    /// Digest of all declarations, however they are divided into modules.
    pub module: Digest,
    pub theory: String,
    pub revision: u32,
    pub checkers: Vec<CertifiedChecker>,
    /// Axioms that some declaration depends on, with their statements.
    pub axioms: Vec<(String, Digest)>,
    /// Axioms that are declared but that nothing depends on. They were not
    /// necessarily permitted.
    pub unused_axioms: Vec<(String, Digest)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum CertError {
    Malformed {
        line: usize,
    },
    /// The certificate names no checker, so it does not say anything.
    NoCheckers,
    /// The certificate is about something else.
    Mismatch {
        what: &'static str,
    },
    /// A checker is not known to follow the revision it was used for.
    UnknownChecker {
        id: String,
        version: String,
    },
    Revoked {
        id: String,
        version: String,
        reason: String,
    },
    /// The module fails the audit with the certified axioms.
    Audit(Vec<Violation>),
    /// Everything else is in order, but no checker implements the revision of the
    /// modules without known gaps. So they may not pass where they came from, or be
    /// wrong. A check only accepts this with
    /// [`allow_other_revision`](crate::CheckOptions::allow_other_revision), and whoever
    /// permits it there can permit it here.
    NotEnough {
        revision: u32,
        /// What is wrong with each checker.
        reasons: Vec<String>,
    },
}

impl fmt::Display for CertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed { line } => write!(f, "malformed certificate, line {line}"),
            Self::NoCheckers => write!(f, "the certificate names no checker"),
            Self::Mismatch { what } => write!(f, "the certificate is for another {what}"),
            Self::UnknownChecker { id, version } => {
                write!(f, "unknown checker {} {}", printable(id), printable(version))
            }
            Self::Revoked { id, version, reason } => {
                write!(f, "{id} {version} is revoked: {reason}")
            }
            Self::Audit(violations) => {
                write!(f, "the module fails the audit")?;
                violations.iter().try_for_each(|violation| write!(f, "; {violation}"))
            }
            Self::NotEnough { revision, reasons } => {
                write!(f, "no checker implements revision {revision} without known gaps")?;
                reasons.iter().try_for_each(|reason| write!(f, "; {reason}"))
            }
        }
    }
}

impl std::error::Error for CertError {}

const HEADER: &str = "llvtp-certificate 1";

impl Certificate {
    pub(crate) fn new(
        module: Digest,
        meta: &Meta,
        checkers: &[CertifiedChecker],
        audit: &AuditReport,
    ) -> Self {
        let (axioms, unused_axioms) = split_axioms(audit);
        Self {
            module,
            theory: meta.theory.clone(),
            revision: meta.theory_revision,
            checkers: checkers.to_vec(),
            axioms,
            unused_axioms,
        }
    }

    /// Whether a checker that implements the modules' own revision without known
    /// gaps accepted. If not, they may not pass where they came from.
    pub fn covers_own_revision(&self, manifest: &Manifest) -> bool {
        self.checkers.iter().any(|checker| checker.implements(manifest, self.revision))
    }

    /// Checks that the certificate is about these modules and still counts:
    /// digests, theory and axioms match, no checker has been revoked, and one of them
    /// [is enough](Self::covers_own_revision). The proofs themselves are not checked
    /// again. The outer error says that the modules could not be read.
    pub fn validate(
        &self,
        manifest: &Manifest,
        modules: &mut dyn Modules,
    ) -> Result<Result<(), CertError>, LoadError> {
        let permit = |(name, digest): &(String, Digest)| PermittedAxiom {
            name: name.clone(),
            digest: Some(*digest),
        };
        let axioms = Some(self.axioms.iter().map(permit).collect());
        let options = AuditOptions { axioms, required: Vec::new() };
        let mut auditor = Auditor::new(manifest, &options);
        let mut library = Library::new();
        let mut meta = None;
        while let Some(Loaded { module, digests, first }) = modules.next_module(&mut library)? {
            auditor.module(&module, &digests, &library, first);
            library.set_attached(auditor.memory());
            meta.get_or_insert_with(|| module.meta().clone());
        }
        let meta = meta.ok_or(LoadError::Nothing)?;
        Ok(self.judge(manifest, &library, &meta, auditor))
    }

    fn judge(
        &self,
        manifest: &Manifest,
        library: &Library,
        meta: &Meta,
        auditor: Auditor<'_>,
    ) -> Result<(), CertError> {
        if self.module != library.digest(0) {
            return Err(CertError::Mismatch { what: "module" });
        }
        if self.theory != meta.theory || self.revision != meta.theory_revision {
            return Err(CertError::Mismatch { what: "theory" });
        }
        if self.checkers.is_empty() {
            return Err(CertError::NoCheckers);
        }
        for checker in &self.checkers {
            let (id, version) = (checker.id.clone(), checker.version.clone());
            if manifest.checker(&id, &version, checker.revision).is_none() {
                return Err(CertError::UnknownChecker { id, version });
            }
            if let Some(revoked) = manifest.revocation(&id, &version, checker.revision) {
                return Err(CertError::Revoked { id, version, reason: revoked.reason.clone() });
            }
        }
        let report = auditor.finish(library).map_err(CertError::Audit)?;
        if split_axioms(&report) != (self.axioms.clone(), self.unused_axioms.clone()) {
            return Err(CertError::Mismatch { what: "set of axioms" });
        }
        // This comes last, because the error says that nothing else is wrong.
        if !self.covers_own_revision(manifest) {
            let reasons = self.checkers.iter();
            let reasons = reasons.map(|checker| checker.shortcoming(manifest, self.revision));
            return Err(CertError::NotEnough {
                revision: self.revision,
                reasons: reasons.collect(),
            });
        }
        Ok(())
    }
}

type NamedDigests = Vec<(String, Digest)>;

fn split_axioms(report: &AuditReport) -> (NamedDigests, NamedDigests) {
    let (used, unused): (Vec<_>, Vec<_>) =
        report.axioms.iter().partition(|axiom| axiom.dependents > 0);
    let pairs = |axioms: Vec<&llvtp_theory::AxiomUse>| {
        axioms.iter().map(|axiom| (axiom.name.clone(), axiom.digest)).collect()
    };
    (pairs(used), pairs(unused))
}

impl fmt::Display for Certificate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "{HEADER}")?;
        writeln!(f, "module {}", self.module)?;
        writeln!(f, "theory {} {}", self.theory, self.revision)?;
        for checker in &self.checkers {
            writeln!(f, "checker {} {} {}", checker.id, checker.version, checker.revision)?;
        }
        // Names come last because they may contain spaces.
        for (name, digest) in &self.axioms {
            writeln!(f, "axiom {digest} {name}")?;
        }
        for (name, digest) in &self.unused_axioms {
            writeln!(f, "unused-axiom {digest} {name}")?;
        }
        Ok(())
    }
}

impl FromStr for Certificate {
    type Err = CertError;

    /// Accepts exactly what [`Display`](fmt::Display) writes.
    fn from_str(text: &str) -> Result<Self, CertError> {
        let mut lines = text.lines().enumerate();
        let mut next = |prefix: &str| {
            let (at, line) = lines.next().unwrap_or_default();
            line.strip_prefix(prefix).ok_or(CertError::Malformed { line: at + 1 })
        };
        next(HEADER)?;
        let module = next("module ")?.parse().map_err(|_| CertError::Malformed { line: 2 })?;
        let theory = next("theory ")?.rsplit_once(' ');
        let theory = theory.and_then(|(name, revision)| Some((name, revision.parse().ok()?)));
        let (theory, revision) = theory.ok_or(CertError::Malformed { line: 3 })?;
        let mut certificate = Self {
            module,
            theory: theory.to_owned(),
            revision,
            checkers: Vec::new(),
            axioms: Vec::new(),
            unused_axioms: Vec::new(),
        };
        for (at, line) in lines {
            let mut read = || {
                let (kind, rest) = line.split_once(' ')?;
                if kind == "checker" {
                    let mut fields = rest.split(' ');
                    let mut field = || fields.next().map(str::to_owned);
                    let (id, version, revision) = (field()?, field()?, field()?);
                    let revision = revision.parse().ok()?;
                    certificate.checkers.push(CertifiedChecker { id, version, revision });
                    return Some(());
                }
                let (digest, name) = rest.split_once(' ')?;
                let axiom = (name.to_owned(), digest.parse().ok()?);
                match kind {
                    "axiom" => certificate.axioms.push(axiom),
                    "unused-axiom" => certificate.unused_axioms.push(axiom),
                    _ => return None,
                }
                Some(())
            };
            read().ok_or(CertError::Malformed { line: at + 1 })?;
        }
        // Anything that would be written differently is not a certificate.
        if certificate.checkers.is_empty() || certificate.to_string() != text {
            return Err(CertError::Malformed { line: 1 });
        }
        Ok(certificate)
    }
}
