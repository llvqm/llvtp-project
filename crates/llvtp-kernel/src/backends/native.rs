use llvtp_lean4_checker::{Options, Outcome, VERSION};

use super::excerpt;
use crate::backend::{Backend, Capabilities, Form, Job, Verdict};

/// The checker that is part of LLVTP. It needs no toolchain.
#[derive(Debug, Clone, Copy, Default)]
pub struct Native;

impl Native {
    pub const CAPABILITIES: Capabilities =
        Capabilities { reports_count: true, enforces_axioms: false, explains_rejection: true };
}

impl Backend for Native {
    fn id(&self) -> &str {
        "llvtp"
    }

    fn version(&self) -> &str {
        VERSION
    }

    fn capabilities(&self) -> Capabilities {
        Self::CAPABILITIES
    }

    fn form(&self) -> Form {
        Form::Program
    }

    fn check(&self, job: &Job<'_>, revision: u32) -> Verdict {
        let program = match job.program() {
            Ok(program) => program,
            Err(error) => return Verdict::Inconclusive(error),
        };
        let mut options = Options::new(revision);
        options.timeout = Some(job.timeout());
        match program.check(&options) {
            Outcome::Correct if program.constants() == job.constant_count() => Verdict::Accepted,
            Outcome::Correct => Verdict::Inconclusive(format!(
                "checked {} constants, but there are {}",
                program.constants(),
                job.constant_count()
            )),
            Outcome::Wrong { declaration, reason } => {
                Verdict::Rejected(excerpt(&format!("{declaration}: {reason}")))
            }
            Outcome::Unfinished { declaration: Some(name), reason } => {
                Verdict::Inconclusive(excerpt(&format!("{name}: {reason}")))
            }
            Outcome::Unfinished { declaration: None, reason } => Verdict::Inconclusive(reason),
        }
    }
}
