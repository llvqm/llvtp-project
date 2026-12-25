use std::io::Write;
use std::time::Duration;

use llvtp_ir::unquoted;
use llvtp4lean::TempDir;
use serde_json::json;

use super::excerpt;
use crate::backend::{Backend, Capabilities, Job, Verdict};
use crate::process;
use crate::toolchain::{Toolchain, ToolchainError};

/// The independent checker `nanoda`, as bundled with a Lean toolchain.
#[derive(Debug, Clone)]
pub struct Nanoda {
    toolchain: Toolchain,
    version: String,
    threads: usize,
}

const PROGRAM: &str = "nanoda_bin";

/// Exit status of a Rust program that panicked, which is how nanoda reports a
/// declaration that does not type check.
const PANICKED: i32 = 101;

impl Nanoda {
    pub const CAPABILITIES: Capabilities =
        Capabilities { reports_count: true, enforces_axioms: true, explains_rejection: false };

    pub fn new(toolchain: Toolchain) -> Result<Self, ToolchainError> {
        if !toolchain.has(PROGRAM) {
            return Err(toolchain.error("has no nanoda"));
        }
        let mut command = toolchain.command(PROGRAM);
        command.arg("--help");
        let output = process::run(&mut command, Duration::from_secs(20))
            .map_err(|failure| toolchain.error(failure.to_string()))?;
        let first = output.stdout.lines().next().unwrap_or_default();
        let version = first.strip_prefix("nanoda_bin ").map(|version| version.trim().to_owned());
        let version = version.ok_or_else(|| toolchain.error("unexpected nanoda version"))?;
        // Leave processors for a second checker and for the caller.
        let threads = std::thread::available_parallelism().map_or(1, |count| count.get() / 2);
        Ok(Self { toolchain, version, threads: threads.clamp(1, 8) })
    }
}

impl Backend for Nanoda {
    fn id(&self) -> &str {
        "nanoda"
    }

    fn version(&self) -> &str {
        &self.version
    }

    fn capabilities(&self) -> Capabilities {
        Self::CAPABILITIES
    }

    fn check(&self, job: &Job<'_>, _revision: u32) -> Verdict {
        let export = match job.lean_export() {
            Ok(path) => path,
            Err(error) => return Verdict::Inconclusive(error),
        };
        // nanoda compares names as text without quotes, so it cannot tell `«a.b»`
        // from `a.b`. That does no harm: the audit, which can, has already
        // decided about the axioms, and these are all that the modules have.
        let axioms: Option<Vec<String>> = job.axioms().iter().map(|name| unquoted(name)).collect();
        let Some(axioms) = axioms else {
            return Verdict::Inconclusive("an axiom has a name that nanoda cannot be told".into());
        };
        let config = json!({
            "export_file_path": export,
            "use_stdin": false,
            "num_threads": self.threads,
            "permitted_axioms": axioms,
            "unpermitted_axiom_hard_error": true,
            "nat_extension": true,
            "string_extension": true,
            "print_success_message": true,
        });
        let write = || {
            let dir = TempDir::new()?;
            let path = dir.path().join("config.json");
            std::fs::File::create_new(&path)?.write_all(config.to_string().as_bytes())?;
            Ok::<_, std::io::Error>((dir, path))
        };
        let (_dir, path) = match write() {
            Ok(written) => written,
            Err(error) => {
                return Verdict::Inconclusive(format!("cannot write the configuration: {error}"));
            }
        };
        let mut command = self.toolchain.command(PROGRAM);
        command.arg(&path);
        let output = process::run(&mut command, job.timeout());
        let output = match output {
            Ok(output) => output,
            Err(error) => return Verdict::Inconclusive(error.to_string()),
        };
        if output.status.code() == Some(PANICKED) {
            return Verdict::Rejected(excerpt(&output.text()));
        }
        let expected = job.constant_count();
        let checked = (output.stdout.strip_prefix("Checked "))
            .and_then(|rest| rest.split_once(" declarations with no typechecker errors"))
            .and_then(|(count, _)| count.parse::<usize>().ok());
        match checked {
            Some(count) if output.status.success() && count == expected => Verdict::Accepted,
            Some(count) => {
                Verdict::Inconclusive(format!("checked {count} of {expected} constants"))
            }
            None => {
                Verdict::Inconclusive(excerpt(&format!("{}: {}", output.status, output.text())))
            }
        }
    }
}
