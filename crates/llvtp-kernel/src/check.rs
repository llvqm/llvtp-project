use std::fmt;
use std::time::Duration;

use llvtp_ir::{Digest, IrError, Library, Limits, Meta};
use llvtp_theory::{AuditOptions, AuditReport, Auditor, Manifest};

use crate::backend::{Backend, Job, LeanExport, Verdict};
use crate::cert::{Certificate, CertifiedChecker};
use crate::source::{LoadError, Loaded, Modules};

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
    /// The audit passed and every checker accepted the modules.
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
    /// Digest of all declarations that were checked, which does not depend on
    /// how they are divided into modules.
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

/// Checkers to run.
pub type Backends<'a> = Vec<Box<dyn Backend + 'a>>;

/// Audits modules and has every checker check all of them together.
///
/// The modules are read, audited and written out for the checkers one at a
/// time. `backends` chooses the checkers when the first module is known.
pub fn check<'b, E: From<LoadError>>(
    manifest: &Manifest,
    limits: &Limits,
    modules: &mut dyn Modules,
    backends: impl FnOnce(&Meta) -> Result<Backends<'b>, E>,
    options: &CheckOptions,
) -> Result<Report, E> {
    let mut library = Library::new();
    let first = modules.next_module(&mut library)?.ok_or(LoadError::Nothing)?;
    let meta = first.module.meta().clone();
    let backends = backends(&meta)?;
    let checkers = qualify_all(manifest, meta.theory_revision, &backends, options);

    let mut auditor = Auditor::new(manifest, &options.audit);
    let mut export = LeanExport::create(limits).map_err(|error| error.to_string());
    let mut next = Some(first);
    while let Some(Loaded { module, digests, first }) = next {
        auditor.module(&module, &digests, &library, first);
        if checkers.is_ok() && auditor.is_clean() {
            export = export.and_then(|mut export| match export.add(&module) {
                Ok(()) => Ok(export),
                Err(error) => Err(error.to_string()),
            });
        }
        let held = export.as_ref().map_or(0, LeanExport::memory);
        if library.memory() + modules.memory() + held + module.memory() > limits.memory {
            let error = IrError::Limit { what: "memory", limit: limits.memory };
            return Err(LoadError::Ir(error).into());
        }
        drop((module, digests));
        next = modules.next_module(&mut library)?;
    }

    let mut report = Report {
        outcome: Outcome::Refused,
        module: library.digest(0),
        audit: None,
        checkers: Vec::new(),
        diagnostics: Vec::new(),
        certificate: None,
    };
    let audited = match auditor.finish() {
        Ok(audited) => audited,
        Err(violations) => {
            report.diagnostics = violations.iter().map(ToString::to_string).collect();
            return Ok(report);
        }
    };
    let checkers = match checkers {
        Ok(checkers) => checkers,
        Err((outcome, message)) => {
            report.audit = Some(audited);
            report.outcome = outcome;
            report.diagnostics.push(message);
            return Ok(report);
        }
    };

    let axioms: Vec<String> = audited.axioms.iter().map(|axiom| axiom.name.clone()).collect();
    let job = &Job {
        lean_export: export.and_then(|export| export.finish().map_err(|error| error.to_string())),
        constant_count: library.constant_count(),
        axioms: &axioms,
        timeout: options.timeout,
    };
    // The checkers need the memory more.
    drop(library);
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
        report.certificate = Some(Certificate::new(report.module, &meta, &checkers, &audited));
    }
    report.checkers = (checkers.into_iter().zip(verdicts))
        .map(|(checker, verdict)| CheckerResult { checker, verdict })
        .collect();
    report.audit = Some(audited);
    Ok(report)
}

/// Says which revision each checker's answer counts for. There must be at
/// least one checker, and every answer must count.
fn qualify_all(
    manifest: &Manifest,
    revision: u32,
    backends: &[Box<dyn Backend + '_>],
    options: &CheckOptions,
) -> Result<Vec<CertifiedChecker>, (Outcome, String)> {
    if backends.is_empty() {
        return Err((Outcome::Unsupported, "no checker was given".into()));
    }
    backends.iter().map(|backend| qualify(manifest, revision, &**backend, options)).collect()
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
