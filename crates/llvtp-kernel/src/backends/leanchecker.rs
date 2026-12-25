use super::excerpt;
use crate::backend::{Backend, Capabilities, Job, Verdict};
use crate::process;
use crate::toolchain::{Toolchain, ToolchainError};

/// Lean's own kernel, through the `leanchecker` program of a toolchain.
#[derive(Debug, Clone)]
pub struct LeanChecker {
    toolchain: Toolchain,
}

const ACCEPTED: &str = "Lean default kernel accepts the solution";

impl LeanChecker {
    pub const CAPABILITIES: Capabilities =
        Capabilities { reports_count: false, enforces_axioms: false, explains_rejection: true };

    pub fn new(toolchain: Toolchain) -> Result<Self, ToolchainError> {
        if !toolchain.has("leanchecker") {
            return Err(toolchain.error("has no leanchecker"));
        }
        Ok(Self { toolchain })
    }
}

impl Backend for LeanChecker {
    fn id(&self) -> &str {
        "leanchecker"
    }

    fn version(&self) -> &str {
        self.toolchain.version()
    }

    fn capabilities(&self) -> Capabilities {
        Self::CAPABILITIES
    }

    fn check(&self, job: &Job<'_>, _revision: u32) -> Verdict {
        let path = match job.lean_export() {
            Ok(path) => path,
            Err(error) => return Verdict::Inconclusive(error),
        };
        let mut command = self.toolchain.command("leanchecker");
        command.arg("--from-export").arg(path);
        let output = match process::run(&mut command, job.timeout()) {
            Ok(output) => output,
            Err(error) => return Verdict::Inconclusive(error.to_string()),
        };
        // The acceptance line alone is not enough: it is also printed when a
        // later comparison of the quotient constants fails.
        if output.status.success() && output.text() == ACCEPTED {
            Verdict::Accepted
        } else if !output.status.success() && output.text().contains(" rejects the solution") {
            Verdict::Rejected(excerpt(&output.text()))
        } else {
            Verdict::Inconclusive(excerpt(&format!("{}: {}", output.status, output.text())))
        }
    }
}
