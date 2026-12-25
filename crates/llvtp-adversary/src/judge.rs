//! What checkers say about a file.

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use llvtp_ir::{Decl, Library, Limits, Module};
use llvtp_kernel::{Backend, Job, LeanChecker, LeanExport, Nanoda, Verdict};
use llvtp_lean4_checker::{Loader, Options, Outcome, Program};
use llvtp_theory::Manifest;
use llvtp4lean::Importer;
use sha2::{Digest, Sha256};

use crate::source::Source;
use crate::{Kind, case};

/// All cases are small. Those that take longer are not worth the time.
const TIMEOUT: Duration = Duration::from_secs(10);

/// Reading and writing terms is recursive here.
pub const STACK: usize = 1 << 28;

/// What Lean's kernel says when it gives up, which `leanchecker` reports as a
/// rejection.
const GIVES_UP: [&str; 2] = ["deep recursion detected", "refused to evaluate"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    Accepted,
    Rejected(String),
    /// Out of time or memory, or something that was not understood.
    Unknown(String),
    /// LLVTP cannot read the file, so no checker is asked.
    Unreadable(String),
}

impl Answer {
    pub fn letter(&self) -> char {
        match self {
            Self::Accepted => 'A',
            Self::Rejected(_) => 'R',
            Self::Unknown(_) => '?',
            Self::Unreadable(_) => '-',
        }
    }

    /// Whether a checker decided. Without that, there is nothing to compare.
    pub fn is_decided(&self) -> bool {
        matches!(self, Self::Accepted | Self::Rejected(_))
    }

    pub fn reason(&self) -> &str {
        match self {
            Self::Accepted => "",
            Self::Rejected(reason) | Self::Unknown(reason) | Self::Unreadable(reason) => reason,
        }
    }
}

impl From<Verdict> for Answer {
    fn from(verdict: Verdict) -> Self {
        match verdict {
            Verdict::Accepted => Self::Accepted,
            Verdict::Rejected(reason) if GIVES_UP.iter().any(|end| reason.contains(end)) => {
                Self::Unknown(reason)
            }
            Verdict::Rejected(reason) => Self::Rejected(reason),
            Verdict::Inconclusive(reason) => Self::Unknown(reason),
        }
    }
}

/// The checkers in the order of their answers. If only the first is asked, there is only
/// one answer.
pub const CHECKERS: [&str; 3] = ["llvtp", "lean", "nanoda"];

/// The answers with their reasons, one line for each checker that was asked.
pub fn details(answers: &[Answer]) -> String {
    let line = |(name, answer): (&&str, &Answer)| {
        let reason: String = answer.reason().chars().take(300).collect();
        format!("    {name}: {} {}\n", answer.letter(), reason.replace('\n', " "))
    };
    CHECKERS.iter().zip(answers).map(line).collect()
}

/// The modules in an export, as LLVTP stores them.
pub fn modules(manifest: &Manifest, export: &str) -> Result<Vec<Module>, String> {
    let mut library = Library::new();
    let mut importer = Importer::new(manifest, Limits::default(), 1 << 18, export.as_bytes());
    let mut modules = Vec::new();
    while let Some(imported) =
        importer.next_module(&mut library).map_err(|error| error.to_string())?
    {
        modules.push(imported.module);
    }
    Ok(modules)
}

/// What LLVTP's checker says.
pub fn llvtp(modules: &[Module], revision: u32) -> Answer {
    let mut loader = Loader::new(1 << 24);
    for module in modules {
        if let Err(error) = loader.add(module) {
            return Answer::Unknown(error.to_string());
        }
    }
    let usual = Options::new(revision);
    let options =
        Options { threads: 1, timeout: Some(TIMEOUT), terms: 1 << 21, stack: 1 << 28, ..usual };
    match Program::from(loader).check(&options) {
        Outcome::Correct => Answer::Accepted,
        Outcome::Wrong { declaration, reason } => {
            Answer::Rejected(format!("{declaration}: {reason}"))
        }
        Outcome::Unfinished { reason, .. } => Answer::Unknown(reason),
    }
}

/// What LLVTP's checker says about many cases, as one letter for each. The other
/// value identifies the cases, since the same letters may belong to others.
pub fn answers(source: &Source, kind: Kind, revision: u32, count: u64) -> (String, String) {
    let manifest = Manifest::lean4();
    let next = AtomicU64::new(0);
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let work = || {
        let mut found = Vec::new();
        loop {
            let number = next.fetch_add(1, Ordering::Relaxed);
            if number >= count {
                return found;
            }
            let case = case(source, kind, 0, number);
            let digest: [u8; 32] = Sha256::digest(&case.export).into();
            let answer = match modules(&manifest, &case.export) {
                Ok(modules) => llvtp(&modules, revision),
                Err(error) => Answer::Unreadable(error),
            };
            assert!(!(case.wrong && answer == Answer::Accepted), "case {number} is wrong");
            found.push((number, answer.letter(), digest));
        }
    };
    let mut all: Vec<_> = std::thread::scope(|scope| {
        let builder = || std::thread::Builder::new().stack_size(STACK);
        let threads: Vec<_> =
            (0..threads).map(|_| builder().spawn_scoped(scope, work).expect("a thread")).collect();
        threads.into_iter().flat_map(|thread| thread.join().expect("no panic")).collect()
    });
    all.sort_unstable_by_key(|(number, ..)| *number);
    let mut digest = Sha256::new();
    all.iter().for_each(|(_, _, case)| digest.update(case));
    let digest = digest.finalize().iter().map(|byte| format!("{byte:02x}")).collect();
    (all.iter().map(|(_, letter, _)| letter).collect(), digest)
}

/// The checkers that come with Lean.
#[derive(Debug)]
pub struct Others {
    pub lean: LeanChecker,
    pub nanoda: Nanoda,
}

impl Others {
    /// What Lean's kernel and nanoda say. All axioms are permitted.
    pub fn ask(&self, modules: &[Module]) -> [Answer; 2] {
        let mut axioms = Vec::new();
        for module in modules {
            for decl in module.decls() {
                if matches!(decl, Decl::Axiom { .. }) {
                    axioms.push(module.display_name(decl.name()));
                }
            }
        }
        let count = modules.iter().map(Module::constant_count).sum();
        let write = || {
            let mut export = LeanExport::create(&Limits::default()).map_err(|e| e.to_string())?;
            for module in modules {
                export.add(module).map_err(|error| error.to_string())?;
            }
            export.finish().map_err(|error| error.to_string())
        };
        match write() {
            Ok(export) => {
                let job = Job::new(export, count, &axioms, TIMEOUT);
                [self.lean.check(&job, 0).into(), self.nanoda.check(&job, 0).into()]
            }
            Err(error) => [Answer::Unknown(error.clone()), Answer::Unknown(error)],
        }
    }
}

/// How the answers of LLVTP, Lean and nanoda differ, and whether this is a known
/// difference that cannot make a wrong proof look right. If only LLVTP was asked, there
/// is nothing to compare, but it may still have accepted something wrong.
pub fn difference(wrong: bool, answers: &[Answer]) -> Option<(&'static str, bool)> {
    use Answer::{Accepted as A, Rejected as R, Unknown as U, Unreadable as N};
    let flags = |reason: &str| {
        let strict =
            ["wrong properties recorded", "unsafe or partial", "wrong number of recursors"];
        strict.iter().any(|end| reason.contains(end))
    };
    Some(match answers {
        _ if wrong && answers.contains(&A) => ("wrong, but accepted", false),
        [_] | [N(_), ..] => return None,
        [A, A, A] | [R(_), R(_), R(_)] | [U(_), U(_), U(_)] => return None,
        [R(reason), A, _] if flags(reason) => {
            ("only LLVTP compares what is recorded about a type", true)
        }
        // The universe is large enough. Lean simplifies the one of the field and does
        // not see any more that it is the same.
        [A, R(reason), _] if reason.contains("Claim.mk x") => {
            ("Lean does not recognize a universe", true)
        }
        [A, R(_), _] => ("LLVTP accepts what Lean rejects", false),
        [R(_), A, _] => ("LLVTP rejects what Lean accepts", false),
        [A, A, R(_)] => ("only nanoda rejects", true),
        [R(_), R(_), A] => ("only nanoda accepts", true),
        _ => ("some give up", true),
    })
}
