use std::fmt;
use std::time::Duration;

use llvtp_ir::{Digest, Module, ModuleDigests};
use llvtp_theory::{AuditOptions, AuditReport, Manifest, audit};

use crate::backend::{Backend, Job, Verdict};
use crate::cert::{Certificate, CertifiedChecker};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOptions {
    pub audit: AuditOptions,
    /// Time limit for each checker.
    pub timeout: Duration,
    /// Accept checkers that implement another revision of the theory. The
    /// certificate then names that revision.
    pub allow_other_revision: bool,
}

impl Default for CheckOptions {
    fn default() -> Self {
        Self {
            audit: AuditOptions::default(),
            timeout: Duration::from_secs(600),
            allow_other_revision: false,
        }
    }
}

/// The result of a check. Only `Accepted` says anything about proofs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// The audit passed and every checker accepted the module.
    Accepted,
    /// A checker found a declaration that is not correct.
    Rejected,
    /// The audit found a violation. No checker was run.
    Refused,
    /// A checker is not known to implement the module's theory revision, or
    /// there is no checker.
    Unsupported,
    /// A checker is revoked for this theory revision.
    Revoked,
    /// Some checkers accepted and some rejected the module.
    Disagreement,
    /// A checker gave no usable answer.
    Inconclusive,
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Accepted => "accepted",
            Self::Rejected => "rejected",
            Self::Refused => "refused",
            Self::Unsupported => "unsupported",
            Self::Revoked => "revoked",
            Self::Disagreement => "disagreement",
            Self::Inconclusive => "inconclusive",
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerResult {
    pub checker: CertifiedChecker,
    pub verdict: Verdict,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    pub outcome: Outcome,
    /// Digest of the module that was checked.
    pub module: Digest,
    /// Present when the audit passed.
    pub audit: Option<AuditReport>,
    /// Empty if no checker was run.
    pub checkers: Vec<CheckerResult>,
    /// Why the module was not accepted.
    pub diagnostics: Vec<String>,
    /// Present exactly when the module was accepted.
    pub certificate: Option<Certificate>,
}

/// Audits a module and has every given checker check it.
pub fn check(
    manifest: &Manifest,
    module: &Module,
    digests: &ModuleDigests,
    backends: &[&dyn Backend],
    options: &CheckOptions,
) -> Report {
    let mut report = Report {
        outcome: Outcome::Refused,
        module: digests.module(),
        audit: None,
        checkers: Vec::new(),
        diagnostics: Vec::new(),
        certificate: None,
    };
    let audited = match audit(manifest, module, digests, &options.audit) {
        Ok(audited) => audited,
        Err(violations) => {
            report.diagnostics = violations.iter().map(ToString::to_string).collect();
            return report;
        }
    };

    let mut checkers = Vec::new();
    for backend in backends {
        match qualify(manifest, module.meta().theory_revision, *backend, options) {
            Ok(checker) => checkers.push(checker),
            Err((outcome, message)) => {
                report.audit = Some(audited);
                report.outcome = outcome;
                report.diagnostics.push(message);
                return report;
            }
        }
    }
    if checkers.is_empty() {
        report.audit = Some(audited);
        report.outcome = Outcome::Unsupported;
        report.diagnostics.push("no checker was given".into());
        return report;
    }

    let axioms: Vec<String> = audited.axioms.iter().map(|axiom| axiom.name.clone()).collect();
    let job = &Job::new(module, &axioms, options.timeout);
    let verdicts: Vec<Verdict> = std::thread::scope(|scope| {
        let running: Vec<_> =
            backends.iter().map(|backend| scope.spawn(move || backend.check(job))).collect();
        (running.into_iter())
            .map(|thread| {
                thread.join().unwrap_or_else(|_| Verdict::Inconclusive("checker panicked".into()))
            })
            .collect()
    });

    let accepted = verdicts.iter().filter(|verdict| **verdict == Verdict::Accepted).count();
    let rejected = verdicts.iter().any(|verdict| matches!(verdict, Verdict::Rejected(_)));
    report.outcome = match (accepted, rejected) {
        (count, _) if count == verdicts.len() => Outcome::Accepted,
        (1.., true) => Outcome::Disagreement,
        (_, true) => Outcome::Rejected,
        _ => Outcome::Inconclusive,
    };
    for (checker, verdict) in checkers.iter().zip(&verdicts) {
        if let Verdict::Rejected(message) | Verdict::Inconclusive(message) = verdict {
            report.diagnostics.push(format!("{} {}: {message}", checker.id, checker.version));
        }
    }
    if report.outcome == Outcome::Accepted {
        let certificate = Certificate::new(module, digests, &checkers, &audited);
        report.certificate = Some(certificate);
    }
    report.checkers = (checkers.into_iter().zip(verdicts))
        .map(|(checker, verdict)| CheckerResult { checker, verdict })
        .collect();
    report.audit = Some(audited);
    report
}

/// Decides whether a checker's answer would count, and for which revision.
fn qualify(
    manifest: &Manifest,
    revision: u32,
    backend: &dyn Backend,
    options: &CheckOptions,
) -> Result<CertifiedChecker, (Outcome, String)> {
    let (id, version) = (backend.id(), backend.version());
    let mut candidates = vec![revision];
    if options.allow_other_revision {
        candidates.extend(manifest.revisions.iter().map(|revision| revision.number).rev());
    }
    let implemented =
        candidates.into_iter().find(|&number| manifest.implements(id, version, number));
    let Some(revision) = implemented else {
        let message = format!(
            "{id} {version} is not known to implement {} revision {revision}",
            manifest.theory
        );
        return Err((Outcome::Unsupported, message));
    };
    if let Some(revoked) = manifest.revocation(id, version, revision) {
        let message = format!(
            "{id} {version} is revoked for {} revision {revision}: {}",
            manifest.theory, revoked.reason
        );
        return Err((Outcome::Revoked, message));
    }
    Ok(CertifiedChecker { id: id.to_owned(), version: version.to_owned(), revision })
}
