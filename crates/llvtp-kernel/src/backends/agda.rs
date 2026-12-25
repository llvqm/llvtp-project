use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use llvtp_source::Source;
use llvtp_theory::Manifest;
use llvtp4agda::{EXPORTER, PREFIX};
use llvtp4lean::TempDir;

use super::{compare, excerpt};
use crate::backend::{Backend, Capabilities, Form, Job, Verdict};
use crate::process::{self, Output, RunError};

/// An installed Agda.
///
/// Agda reads only source. So the modules are written as source, and whether this came
/// out as it should is part of the check:
///
/// 1. Agda checks the source with `--safe` and `--without-K`. It has nothing but its own
///    library, and no settings of the user.
/// 2. Another process exports what came of it, with a program that is written in Agda.
///    This must be the declarations that were to be checked, with the same digests.
///    Agda has no list of all that a module declares, so this asks for them by name.
///
/// All of this is Agda's own code but for the exporter, which has to be trusted. Unlike
/// Rocq, Agda has no second program that checks the result again.
#[derive(Debug, Clone)]
pub struct Agda {
    prefix: PathBuf,
    version: String,
}

/// Agda ends with this if something is wrong with the source.
const SOURCE_ERROR: i32 = 42;

impl Agda {
    pub const CAPABILITIES: Capabilities =
        Capabilities { reports_count: true, enforces_axioms: true, explains_rejection: true };

    /// `prefix` is a directory with the program in `bin` and its data files in `share`, as
    /// docs/agda-profile.md says. This runs the program, so never pass on what a file says.
    pub fn new(prefix: &Path) -> Result<Self, String> {
        // It is used from another directory.
        let prefix =
            prefix.canonicalize().map_err(|error| format!("{}: {error}", prefix.display()))?;
        let mut agda = Self { prefix, version: String::new() };
        if !agda.tool().exists() {
            return Err(format!("{} does not exist", agda.tool().display()));
        }
        let mut command = Command::new(agda.tool());
        command.env_clear().arg("--numeric-version");
        let output = process::run(&mut command, Duration::from_secs(20))
            .map_err(|error| error.to_string())?;
        agda.version = match (output.status.success(), output.stdout.trim()) {
            (true, version) if version.starts_with(|c: char| c.is_ascii_digit()) => version.into(),
            _ => return Err(format!("unexpected version: {}", output.text())),
        };
        // Without them, Agda would write them to the user's directories.
        let library = agda.data().join(&agda.version).join("lib/prim/Agda/Primitive.agda");
        if !library.exists() {
            return Err(format!("{} does not exist", library.display()));
        }
        Ok(agda)
    }

    fn tool(&self) -> PathBuf {
        self.prefix.join("bin/agda")
    }

    fn data(&self) -> PathBuf {
        self.prefix.join("share")
    }

    /// Checks a file with Agda's own library and nothing else.
    fn command(&self, home: &Path, dir: &Path, file: &Path) -> Command {
        let mut command = Command::new(self.tool());
        command.env_clear().env("PATH", "/usr/bin:/bin").env("HOME", home).env("TMPDIR", home);
        command.env("AGDA_DIR", home).env("Agda_datadir", self.data());
        command.args(["--no-libraries", "--no-default-libraries", "-i", "."]);
        command.current_dir(dir).arg(file);
        command
    }

    fn examine(&self, source: &Source, timeout: Duration) -> Result<(), Verdict> {
        let start = Instant::now();
        let failed = |error: std::io::Error| Verdict::Inconclusive(error.to_string());
        let dir = TempDir::new().map_err(failed)?;
        let dir = dir.path().canonicalize().map_err(failed)?;
        let [library, home] = ["library", "home"].map(|name| dir.join(name));
        fs::create_dir(&home).map_err(failed)?;
        let left = || timeout.saturating_sub(start.elapsed());
        let not_run = |error: RunError| Verdict::Inconclusive(error.to_string());

        let logical = source.library.join(".");
        let file: PathBuf = source.library.iter().collect::<PathBuf>().with_extension("agda");
        let parent = library.join(&file);
        fs::create_dir_all(parent.parent().expect("it has a name")).map_err(failed)?;
        // Agda looks for the nearest file like this, up to the root of the file system, and
        // reads the results of earlier runs from beside it. Others can write to some of
        // those directories.
        fs::write(library.join("llvtp.agda-lib"), "include: .\n").map_err(failed)?;
        fs::write(library.join(&file), &source.text).map_err(failed)?;
        let output =
            process::run(&mut self.command(&home, &library, &file), left()).map_err(not_run)?;
        if !output.status.success() {
            return Err(refusal(&output));
        }

        let names = source.declarations.iter().map(|(name, _)| &**name);
        fs::write(library.join("LlvtpExport.agda"), EXPORTER).map_err(failed)?;
        fs::write(library.join("LlvtpRun.agda"), llvtp4agda::run(&self.version, &logical, names))
            .map_err(failed)?;
        let messages = dir.join("messages");
        let file = File::create_new(&messages).map_err(failed)?;
        let mut command = self.command(&home, &library, Path::new("LlvtpRun.agda"));
        let output = process::run_into(&mut command, file, left()).map_err(not_run)?;
        let mut export = String::new();
        let mut others = String::new();
        for line in BufReader::new(File::open(&messages).map_err(failed)?).lines() {
            let line = line.map_err(failed)?;
            let (text, line) = match line.strip_prefix(PREFIX) {
                Some(line) => (&mut export, line),
                None => (&mut others, &*line),
            };
            text.extend([line, "\n"]);
        }
        if !output.status.success() {
            let message = format!("cannot compare the result: {others}{}", output.stderr);
            return Err(Verdict::Inconclusive(excerpt(&message)));
        }
        compare(&Manifest::agda_draft(), source, export.as_bytes())
            .map_err(|message| Verdict::Inconclusive(excerpt(&message)))
    }
}

/// What an error of Agda means. Only those about types, termination and missing cases
/// speak against a proof.
fn refusal(output: &Output) -> Verdict {
    const WRONG: [&str; 6] = [
        "UnequalTerms",
        "UnequalTypes",
        "TerminationIssue",
        "CoverageIssue",
        "NotStrictlyPositive",
        "SplitError.UnificationStuck",
    ];
    let text = output.text();
    // The first error has a name, such as `T.agda:8.17-38: error: [UnequalTerms]`.
    let name = text.split_once(": error: [").and_then(|(_, rest)| rest.split_once(']'));
    let is_wrong = output.status.code() == Some(SOURCE_ERROR)
        && name.is_some_and(|(name, _)| WRONG.contains(&name));
    // What was checked before is of no interest.
    let lines = text.lines().filter(|line| !line.trim_start().starts_with("Checking "));
    let text = lines.collect::<Vec<_>>().join("\n");
    if is_wrong {
        Verdict::Rejected(excerpt(&text))
    } else {
        Verdict::Inconclusive(excerpt(&format!("{}: {text}", output.status)))
    }
}

impl Backend for Agda {
    fn id(&self) -> &str {
        "agda"
    }

    fn version(&self) -> &str {
        &self.version
    }

    fn capabilities(&self) -> Capabilities {
        Self::CAPABILITIES
    }

    fn form(&self) -> Form {
        Form::Source
    }

    fn check(&self, job: &Job<'_>, _revision: u32) -> Verdict {
        let source = match job.source() {
            Ok(source) => source,
            Err(error) => return Verdict::Inconclusive(error),
        };
        match self.examine(source, job.timeout()) {
            Ok(()) => Verdict::Accepted,
            Err(verdict) => verdict,
        }
    }
}
