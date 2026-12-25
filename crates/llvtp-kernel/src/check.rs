use std::fmt;
use std::time::Duration;

use llvtp_ir::{Digest, IrError, Library, Limits, Meta};
use llvtp_lean4_checker::{Loader, Program};
use llvtp_theory::{AuditOptions, AuditReport, Auditor, Manifest};

use crate::backend::{Backend, Form, Job, LeanExport, Verdict};
use crate::cert::{Certificate, CertifiedChecker};
use crate::source::{LoadError, Loaded, Modules, source_emitter};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckOptions {
    pub audit: AuditOptions,
    /// Time limit for each checker.
    pub timeout: Duration,
    /// Accept even if every checker follows another revision of the theory than
    /// the modules or has known gaps. The certificate names the revisions.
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
    /// A checker is unknown, none implements the modules' theory revision
    /// without known gaps, or there is none.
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
/// The modules are read, audited and prepared for the checkers one at a time.
/// `backends` chooses the checkers when the first module is known. It is only
/// asked if the manifest knows the release that the module claims to be from, so
/// a file cannot choose which programs are started.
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
    let known = manifest.knows(&meta);
    let backends = if known { backends(&meta)? } else { Vec::new() };
    let checkers = if known {
        qualify_all(manifest, meta.theory_revision, &backends, options)
    } else {
        Err((Outcome::Refused, "the release is not known".into()))
    };

    let mut auditor = Auditor::new(manifest, &options.audit);
    let reads = |form| backends.iter().any(|backend| backend.form() == form);
    let unused = || "no checker needs it".to_owned();
    let mut export = if reads(Form::LeanExport) {
        LeanExport::create(limits).map_err(|error| error.to_string())
    } else {
        Err(unused())
    };
    let mut loader = if reads(Form::Program) { Ok(Loader::new(usize::MAX)) } else { Err(unused()) };
    let mut source = match source_emitter(&manifest.theory) {
        Some(emitter) if reads(Form::Source) => Ok(emitter),
        _ => Err(unused()),
    };
    let mut next = Some(first);
    while let Some(Loaded { module, digests, first }) = next {
        auditor.module(&module, &digests, &library, first);
        if checkers.is_ok() && auditor.is_clean() {
            export = export.and_then(|mut export| match export.add(&module) {
                Ok(()) => Ok(export),
                Err(error) => Err(error.to_string()),
            });
            loader = loader.and_then(|mut loader| match loader.add(&module) {
                Ok(()) => Ok(loader),
                Err(error) => Err(error.to_string()),
            });
            source = source.and_then(|mut source| match source.module(&module, &digests) {
                Ok(()) => Ok(source),
                Err(error) => Err(error.to_string()),
            });
        }
        let held = export.as_ref().map_or(0, LeanExport::memory)
            + loader.as_ref().map_or(0, Loader::memory)
            + source.as_ref().map_or(0, |source| source.memory());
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
        program: loader.map(Program::from),
        source: source.and_then(|source| source.finish().map_err(|error| error.to_string())),
        constant_count: library.constant_count(),
        axioms: &axioms,
        timeout: options.timeout,
    };
    // The checkers need the memory more.
    drop(library);
    let verdicts: Vec<Verdict> = std::thread::scope(|scope| {
        let running: Vec<_> = (backends.iter().zip(&checkers))
            .map(|(backend, checker)| scope.spawn(|| backend.check(job, checker.revision)))
            .collect();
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

/// Says which revision each checker's answer counts for.
///
/// All checkers have to accept, so one that implements the modules' own
/// revision without gaps is enough for what an acceptance claims. Others can
/// only add to it.
fn qualify_all(
    manifest: &Manifest,
    revision: u32,
    backends: &[Box<dyn Backend + '_>],
    options: &CheckOptions,
) -> Result<Vec<CertifiedChecker>, (Outcome, String)> {
    let checkers: Vec<CertifiedChecker> = (backends.iter())
        .map(|backend| qualify(manifest, revision, &**backend))
        .collect::<Result<_, _>>()?;
    let Some(first) = checkers.first() else {
        return Err((Outcome::Unsupported, "no checker was given".into()));
    };
    let decisive = checkers.iter().any(|checker| checker.implements(manifest, revision));
    if !decisive && !options.allow_other_revision {
        let CertifiedChecker { id, version, revision: followed } = first;
        let known = manifest.checker(id, version, *followed);
        let reason = match known {
            Some(checker) if *followed == revision => {
                format!("is not enough alone, as it accepts {}", checker.gaps.join(" and "))
            }
            _ => format!("follows {} revision {followed}, not {revision}", manifest.theory),
        };
        return Err((Outcome::Unsupported, format!("{id} {version} {reason}")));
    }
    Ok(checkers)
}

/// Decides for which revision a checker's answer counts: the modules' own if it
/// follows that, otherwise the latest that it does.
pub(crate) fn qualify(
    manifest: &Manifest,
    revision: u32,
    backend: &dyn Backend,
) -> Result<CertifiedChecker, (Outcome, String)> {
    let (id, version) = (backend.id(), backend.version());
    let others = manifest.revisions.iter().map(|revision| revision.number).rev();
    let followed = std::iter::once(revision)
        .chain(others)
        .find(|&number| manifest.checker(id, version, number).is_some());
    let Some(revision) = followed else {
        let theory = &manifest.theory;
        let message = format!("{id} {version} is not known to follow any revision of {theory}");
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
