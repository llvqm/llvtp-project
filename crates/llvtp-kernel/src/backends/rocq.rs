use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use llvtp_ir::{Limits, ModuleDigests};
use llvtp_theory::Manifest;
use llvtp4lean::TempDir;
use llvtp4rocq::Source;

use super::excerpt;
use crate::backend::{Backend, Capabilities, Form, Job, Verdict};
use crate::process::{self, Output};

/// An installed Rocq, together with the exporter from `rocq/` that was built for it.
///
/// Rocq reads only source and its own compiled files. So the modules are written as
/// source, and whether this came out as it should is part of the check:
///
/// 1. `rocq compile` makes a compiled file from the source. It has nothing but the
///    core library, and no settings or plugins of the user.
/// 2. `rocqchk`, which does not share the elaborator, checks that file and says that
///    it relies on no axiom and on no check that was turned off.
/// 3. Another process exports what the file has. This must be the declarations that
///    were to be checked, with the same digests, and no others.
///
/// All of this is Rocq's own code but for the exporter, which has to be trusted.
#[derive(Debug, Clone)]
pub struct Rocq {
    prefix: PathBuf,
    exporter: PathBuf,
    version: String,
}

/// The file that runs the exporter.
const RUN: &str = "llvtp_run.v";
const EXPORT: &str = "export.ndjson";

impl Rocq {
    pub const CAPABILITIES: Capabilities =
        Capabilities { reports_count: true, enforces_axioms: true, explains_rejection: true };

    /// `prefix` is the directory that Rocq was installed into and `exporter` the one
    /// that `scripts/rocq_exporter.sh` made. This runs a program from `prefix`, so
    /// never pass on what a file says.
    pub fn new(prefix: &Path, exporter: &Path) -> Result<Self, String> {
        // They are used from another directory.
        let absolute = |path: &Path| {
            path.canonicalize().map_err(|error| format!("{}: {error}", path.display()))
        };
        let (prefix, exporter) = (absolute(prefix)?, absolute(exporter)?);
        let mut rocq = Self { prefix, exporter, version: String::new() };
        for needed in [rocq.tool("rocq"), rocq.tool("rocqchk"), rocq.core()] {
            if !needed.exists() {
                return Err(format!("{} does not exist", needed.display()));
            }
        }
        let mut command = Command::new(rocq.tool("rocq"));
        command.env_clear().arg("--print-version");
        let output = process::run(&mut command, Duration::from_secs(20))
            .map_err(|error| error.to_string())?;
        // 9.3.0 5.5.2, where the second is the version of OCaml.
        rocq.version = match (output.status.success(), output.stdout.split_whitespace().next()) {
            (true, Some(version)) => version.to_owned(),
            _ => return Err(format!("unexpected version: {}", output.text())),
        };
        Ok(rocq)
    }

    fn tool(&self, name: &str) -> PathBuf {
        self.prefix.join("bin").join(name)
    }

    fn core(&self) -> PathBuf {
        self.prefix.join("lib/coq/theories")
    }

    /// A command that knows the core library and nothing else.
    fn command(&self, tool: &str, options: &[&str], home: &Path) -> Command {
        let mut command = Command::new(self.tool(tool));
        command.env_clear().env("PATH", "/usr/bin:/bin");
        command.env("HOME", home).env("TMPDIR", home);
        command.args(options).arg("-boot").arg("-R").arg(self.core()).arg("Corelib");
        command
    }

    fn examine(&self, source: &Source, timeout: Duration) -> Result<(), Verdict> {
        let start = Instant::now();
        let run = |command: &mut Command| -> Result<Output, Verdict> {
            process::run(command, timeout.saturating_sub(start.elapsed()))
                .map_err(|error| Verdict::Inconclusive(error.to_string()))
        };
        let failed = |error: std::io::Error| Verdict::Inconclusive(error.to_string());
        let dir = TempDir::new().map_err(failed)?;
        let home = dir.path().canonicalize().map_err(failed)?;
        let [library, runs] = ["library", "run"].map(|name| home.join(name));

        let logical = source.library.join(".");
        let file: PathBuf = source.library.iter().collect::<PathBuf>().with_extension("v");
        fs::create_dir_all(library.join(&file).parent().expect("it has a name")).map_err(failed)?;
        fs::write(library.join(&file), &source.text).map_err(failed)?;
        let mut compile = vec!["compile", "-q", "-noinit", "-noglob", "-w", "none"];
        // No proof here needs them, and they had errors of their own.
        compile.extend(["-bytecode-compiler", "no", "-native-compiler", "no"]);
        let mut command = self.command("rocq", &compile, &home);
        command.current_dir(&library).args(["-Q", ".", ""]).arg(&file);
        let output = run(&mut command)?;
        if !output.status.success() {
            return Err(refusal(&output));
        }

        let mut command = self.command("rocqchk", &["-silent", "-o"], &home);
        command.current_dir(&library).args(["-Q", ".", "", &logical]);
        let output = run(&mut command)?;
        // The report is on the error stream. Nothing else may be on either.
        if !output.status.success() || !is_unconditional(&output.text()) {
            let message = format!("rocqchk does not agree: {}: {}", output.status, output.text());
            return Err(Verdict::Inconclusive(excerpt(&message)));
        }

        fs::create_dir(&runs).map_err(failed)?;
        let script = format!(
            "Require {logical}.\nDeclare ML Module \"llvtp-rocq-export.plugin\".\n\
             LLVTP Export \"{logical}\" \"{EXPORT}\".\n"
        );
        fs::write(runs.join(RUN), script).map_err(failed)?;
        let mut command = self.command("rocq", &compile, &home);
        command.current_dir(&runs).arg("-Q").arg(&library).arg("");
        command.arg("-I").arg(self.exporter.join("src")).arg("-I").arg(&self.exporter).arg(RUN);
        let output = run(&mut command)?;
        if !output.status.success() {
            let message = format!("cannot compare the result: {}", output.text());
            return Err(Verdict::Inconclusive(excerpt(&message)));
        }
        let file = File::open(runs.join(EXPORT)).map_err(failed)?;
        compare(source, BufReader::new(file))
            .map_err(|message| Verdict::Inconclusive(excerpt(&message)))
    }
}

/// Whether what Rocq made of the source is what the source was written for.
fn compare(source: &Source, export: impl std::io::BufRead) -> Result<(), String> {
    let (manifest, limits) = (Manifest::rocq_draft(), Limits::default());
    let cannot = |error: &dyn std::fmt::Display| format!("cannot compare the result: {error}");
    let module = llvtp4rocq::import(&manifest, &limits, export).map_err(|e| cannot(&e))?;
    let digests = ModuleDigests::compute(&module, &limits).map_err(|error| cannot(&error))?;
    let found: BTreeSet<_> = module
        .decl_ids()
        .map(|id| (module.display_name(module.decl(id).name()), digests.decl(id).semantic_closure))
        .collect();
    let expected: BTreeSet<_> = source.declarations.iter().cloned().collect();
    if found == expected {
        return Ok(());
    }
    let names: BTreeSet<_> = found.symmetric_difference(&expected).map(|(name, _)| name).collect();
    let names: Vec<_> = names.iter().take(10).map(|name| format!("`{name}`")).collect();
    Err(format!("Rocq made something else of the source: {}", names.join(", ")))
}

/// What an error of `rocq compile` means.
///
/// It comes from the elaborator, which has checks of its own before the kernel sees
/// anything. Only errors about types and universes speak against a proof.
fn refusal(output: &Output) -> Verdict {
    const WRONG: [&str; 4] = [
        "while it is expected to have type",
        "Universe constraints are not implied by the ones declared",
        "Illegal application",
        "Incorrect elimination of",
    ];
    let text = output.text();
    // Rocq breaks lines anywhere.
    let words = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let is_wrong = output.status.code() == Some(1)
        && !words.contains("Anomaly")
        && WRONG.iter().any(|wrong| words.contains(wrong));
    if is_wrong {
        Verdict::Rejected(excerpt(&text))
    } else {
        Verdict::Inconclusive(excerpt(&format!("{}: {text}", output.status)))
    }
}

/// Whether the report of `rocqchk` says that nothing is assumed.
fn is_unconditional(report: &str) -> bool {
    const EXPECTED: [&str; 9] = [
        "CONTEXT SUMMARY",
        "===============",
        "* Theory: Set is predicative",
        "* Theory: Rewrite rules are not allowed",
        "* Axioms: <none>",
        "* Constants/Inductives relying on type-in-type: <none>",
        "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
        "* Inductives whose positivity is assumed: <none>",
        // What follows is a list of names. This is how Rocq is unless told otherwise.
        "* Inductives relying on indices not mattering:",
    ];
    let mut lines = report.lines().map(str::trim).filter(|line| !line.is_empty());
    let starts = EXPECTED[..8].iter().all(|expected| lines.next() == Some(expected));
    let last = lines.next().and_then(|line| line.strip_prefix(EXPECTED[8]));
    starts
        && last.is_some_and(|rest| matches!(rest.trim(), "" | "<none>"))
        && lines.all(|line| line.starts_with("Corelib.") && !line.contains(char::is_whitespace))
}

impl Backend for Rocq {
    fn id(&self) -> &str {
        "rocq"
    }

    fn version(&self) -> &str {
        &self.version
    }

    fn capabilities(&self) -> Capabilities {
        Self::CAPABILITIES
    }

    fn form(&self) -> Form {
        Form::RocqSource
    }

    fn check(&self, job: &Job<'_>, _revision: u32) -> Verdict {
        let source = match job.rocq_source() {
            Ok(source) => source,
            Err(error) => return Verdict::Inconclusive(error),
        };
        match self.examine(source, job.timeout()) {
            Ok(()) => Verdict::Accepted,
            Err(verdict) => verdict,
        }
    }
}
