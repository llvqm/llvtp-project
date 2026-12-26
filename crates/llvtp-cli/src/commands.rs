use std::collections::{BTreeMap, HashMap};
use std::fmt::Display;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Write};
use std::time::Duration;

use llvtp_ir::{
    ClosedTerm, Decl, Digest, IrError, Library, LinkedId, Meta, encode_within, printable,
    printable_lines,
};
use llvtp_kernel::{
    Backends, CertError, Certificate, CheckOptions, Choice, EnvError, Environment, Files,
    LoadError, LoadOptions, Loaded, Modules, Outcome, Output, Report, TermError,
    write_prover_source,
};
use llvtp_theory::{AuditOptions, Manifest, PermittedAxiom};
use llvtp4lean::{Emitter, emit_term};

use crate::args::Args;

pub enum Error {
    Usage(String),
    Failed(String),
}

impl From<LoadError> for Error {
    fn from(error: LoadError) -> Self {
        failed(error)
    }
}

impl From<EnvError> for Error {
    fn from(error: EnvError) -> Self {
        failed(error)
    }
}

fn failed(error: impl Display) -> Error {
    Error::Failed(error.to_string())
}

type Result<T, E = Error> = std::result::Result<T, E>;

/// Runs a command. `Ok(false)` means that it worked and the answer is no.
pub fn run(mut words: Vec<String>) -> Result<bool> {
    if words.is_empty() {
        return Err(Error::Usage("no command given".into()));
    }
    let command = words.remove(0);
    let args = Args::new(words);
    match command.as_str() {
        "import" => import(args),
        "export" => export(args),
        "check" => check(args),
        "term" => term(args),
        "certificate" => certificate(args),
        "info" => info(args),
        "diff" => diff(args),
        "help" | "--help" | "-h" => {
            print!("{}", crate::USAGE);
            Ok(true)
        }
        "version" | "--version" => {
            println!("llvtp {}", env!("CARGO_PKG_VERSION"));
            Ok(true)
        }
        other => Err(Error::Usage(format!("unknown command {other}"))),
    }
}

/// Removes the options that say how to read files, and which theory they are from.
fn load_options(args: &mut Args) -> Result<(Manifest, LoadOptions)> {
    let theory = args.value("--theory")?.unwrap_or_else(|| "lean4".into());
    let manifest = Manifest::builtin(&theory)
        .ok_or_else(|| Error::Usage(format!("unknown theory {theory}")))?;
    let mut options = LoadOptions::default();
    if let Some(size) = args.value("--max-memory")? {
        options.limits.memory = memory_size(&size)
            .ok_or_else(|| Error::Usage("--max-memory needs a size such as 512M".into()))?;
    }
    Ok((manifest, options))
}

fn memory_size(text: &str) -> Option<u64> {
    let (digits, shift) = match text.char_indices().next_back()? {
        (at, 'K') => (&text[..at], 10),
        (at, 'M') => (&text[..at], 20),
        (at, 'G') => (&text[..at], 30),
        _ => (text, 0),
    };
    digits.parse::<u64>().ok()?.checked_mul(1 << shift).filter(|&size| size > 0)
}

fn in_file(path: &str, error: impl Display) -> Error {
    Error::Failed(format!("{path}: {error}"))
}

fn import(mut args: Args) -> Result<bool> {
    let (manifest, mut options) = load_options(&mut args)?;
    let terms = args.value("--module-terms")?;
    let base = args.values("--base")?;
    if manifest.theory != "lean4" && (terms.is_some() || !base.is_empty()) {
        return Err(Error::Usage("--base and --module-terms require lean4".into()));
    }
    if let Some(terms) = terms {
        let terms = terms.parse().ok().filter(|&terms| terms > 0);
        options.module_terms =
            terms.ok_or_else(|| Error::Usage("--module-terms needs a number".into()))?;
    }
    let output = args.value("-o")?.ok_or_else(|| Error::Usage("import needs -o FILE".into()))?;
    let [input] = args.positional()?;

    let mut library = Library::new();
    let mut files = Files::new(&manifest, options.clone(), &base);
    while let Some(loaded) = files.next_module(&mut library)? {
        loaded.require_theory(&manifest)?;
    }
    let (base_len, base_constants) = (library.len(), library.constant_count());

    let limits = options.limits.clone();
    let mut out = Output::create(&output).map_err(|error| in_file(&output, error))?;
    let mut files = Files::new(&manifest, options, [&input]);
    let mut modules = 0;
    while let Some(loaded) = files.next_module(&mut library)? {
        loaded.require_theory(&manifest)?;
        let module = loaded.module;
        let bytes =
            encode_within(&module, &library, &limits).map_err(|error| in_file(&output, error))?;
        out.write_all(&bytes).map_err(|error| in_file(&output, error))?;
        modules += 1;
    }
    out.finish().map_err(|error| in_file(&output, error))?;
    println!("module {}", library.digest(base_len));
    println!("parts {modules}");
    println!("declarations {}", library.len() - base_len);
    println!("constants {}", library.constant_count() - base_constants);
    if !base.is_empty() {
        println!("with base {}", library.digest(0));
    }
    Ok(true)
}

fn export(mut args: Args) -> Result<bool> {
    let (manifest, options) = load_options(&mut args)?;
    let output = args.value("-o")?;
    let inputs = args.files(1)?;
    match output {
        None => {
            let out = BufWriter::with_capacity(1 << 20, io::stdout().lock());
            write_export(&manifest, options, &inputs, out)?;
        }
        Some(path) => {
            let out = Output::create(&path).map_err(|error| in_file(&path, error))?;
            let out = write_export(&manifest, options, &inputs, out)?;
            out.finish().map_err(|error| in_file(&path, error))?;
        }
    }
    Ok(true)
}

fn write_export<W: Write>(
    manifest: &Manifest,
    options: LoadOptions,
    inputs: &[String],
    mut out: W,
) -> Result<W> {
    let limits = options.limits.clone();
    let mut library = Library::new();
    let mut files = Files::new(manifest, options, inputs);
    if manifest.theory != "lean4" {
        write_prover_source(manifest, &limits, &mut files, &mut out)?;
        out.flush().map_err(failed)?;
        return Ok(out);
    }
    let mut emitter = Emitter::new(out, &limits);
    while let Some(loaded) = files.next_module(&mut library)? {
        loaded.require_theory(manifest)?;
        let module = loaded.module;
        emitter.module(&module).map_err(failed)?;
        let used = library.memory() + files.memory() + emitter.memory() + module.memory();
        if used > limits.memory {
            return Err(failed(IrError::Limit { what: "memory", limit: limits.memory }));
        }
    }
    emitter.finish().map_err(failed)
}

/// Reads `NAME`, `NAME=DIGEST` or `NAME=`. A name can contain `=` itself, so
/// the last one counts.
fn permitted_axiom(text: &str) -> Result<PermittedAxiom> {
    let (name, digest) = match text.rsplit_once('=') {
        Some((name, "")) => (name, None),
        Some((name, digest)) => {
            let digest = digest.parse().map_err(|error| {
                let hint = format!("write `{text}=` if this is the name of the axiom");
                Error::Usage(format!("--axiom {text}: {error}; {hint}"))
            })?;
            (name, Some(digest))
        }
        None => (text, None),
    };
    Ok(PermittedAxiom { name: name.to_owned(), digest })
}

/// Which checkers to run, and how.
struct Checks {
    names: Vec<String>,
    toolchain: Option<String>,
    options: CheckOptions,
}

/// Removes the options that say how to check modules.
fn checks(args: &mut Args, manifest: &Manifest, default: &str) -> Result<Checks> {
    let known = llvtp_kernel::checkers(&manifest.theory);
    let mut names = args.values("--backend")?;
    if args.flag("--cross-check") {
        names.extend(known.iter().map(|&name| name.to_owned()));
    } else if names.is_empty() {
        names.push(default.to_owned());
    }
    names.sort_unstable();
    names.dedup();
    let toolchain = args.value("--toolchain")?;
    let required = args.values("--require")?;
    let extra = args.values("--axiom")?;
    let no_defaults = args.flag("--no-default-axioms");
    let allow_other_revision = args.flag("--allow-other-revision");
    let timeout = args.value("--timeout")?;

    let mut options = CheckOptions { allow_other_revision, ..CheckOptions::default() };
    if let Some(seconds) = timeout {
        let seconds = seconds.parse().ok().filter(|&seconds| seconds > 0);
        let seconds = seconds.ok_or_else(|| Error::Usage("--timeout needs a number".into()))?;
        options.timeout = Duration::from_secs(seconds);
    }
    if let Some(name) = names.iter().find(|name| !known.contains(&name.as_str())) {
        return Err(Error::Usage(format!("unknown backend {name} for {}", manifest.theory)));
    }
    let mut axioms: Vec<PermittedAxiom> =
        extra.iter().map(|text| permitted_axiom(text)).collect::<Result<_>>()?;
    if !no_defaults {
        axioms.extend(manifest.permitted_by_default());
    }
    options.audit = AuditOptions { axioms: Some(axioms), required };
    Ok(Checks { names, toolchain, options })
}

impl Checks {
    /// Finds the checkers, by default in the toolchain of the first module.
    fn backends(&self, meta: &Meta) -> Result<Backends<'static>> {
        let toolchain = Choice::new(self.toolchain.as_deref(), meta);
        llvtp_kernel::backends(self.names.iter().map(String::as_str), toolchain).map_err(failed)
    }
}

fn check(mut args: Args) -> Result<bool> {
    let (manifest, load) = load_options(&mut args)?;
    let default = llvtp_kernel::checkers(&manifest.theory)[0];
    let checks = checks(&mut args, &manifest, default)?;
    let output = args.value("--certificate")?;
    let inputs = args.files(1)?;

    let limits = load.limits.clone();
    let mut files = Files::new(&manifest, load, &inputs);
    let backends = |meta: &Meta| checks.backends(meta);
    let report = llvtp_kernel::check(&manifest, &limits, &mut files, backends, &checks.options)?;

    println!("{}", report.outcome);
    println!("module {}", report.module);
    for result in &report.checkers {
        let checker = &result.checker;
        println!("checker {} {} (revision {})", checker.id, checker.version, checker.revision);
    }
    if let Some(audit) = &report.audit {
        println!("pinned primitives {}", audit.primitives.len());
        for axiom in &audit.axioms {
            let status = match (axiom.permitted, axiom.pinned) {
                (true, true) => "permitted",
                (true, false) => "permitted by name only",
                (false, _) => "not permitted, but unused",
            };
            let name = printable(&axiom.name);
            let (digest, uses) = (axiom.digest, axiom.dependents);
            println!("axiom {name} {digest} ({status}; {uses} dependents)");
        }
    }
    show_diagnostics(&report);
    if let (Some(path), Some(certificate)) = (output, &report.certificate) {
        Output::save(&path, certificate.to_string().as_bytes())
            .map_err(|error| in_file(&path, error))?;
    }
    Ok(report.outcome == Outcome::Accepted)
}

/// Reads a term from a file, or from standard input for `-`.
fn read_term(environment: &Environment, path: &str) -> Result<ClosedTerm> {
    let term = if path == "-" {
        environment.read_term(io::stdin().lock())
    } else {
        let file = File::open(path).map_err(|error| in_file(path, error))?;
        environment.read_term(BufReader::new(file))
    };
    term.map_err(|error| in_file(path, error))
}

/// Answers a question about terms after checking the modules they use.
fn term(mut args: Args) -> Result<bool> {
    let (manifest, load) = load_options(&mut args)?;
    if manifest.theory != "lean4" {
        return Err(Error::Usage(format!("term does not support {}", manifest.theory)));
    }
    let checks = checks(&mut args, &manifest, "llvtp")?;
    let output = args.value("-o")?;
    let mut words = args.files(1)?;
    let question = words.remove(0);
    let count = match question.as_str() {
        "type" => 1,
        "proof" | "equal" => 2,
        _ => return Err(Error::Usage(format!("unknown question {question}"))),
    };
    if words.len() <= count {
        let expected = format!("term {question} needs {count} terms and the modules they use");
        return Err(Error::Usage(expected));
    }
    if output.is_some() && question != "type" {
        return Err(Error::Usage(format!("term {question} does not write a file")));
    }
    let files = words.split_off(count);

    let mut environment = Environment::new(manifest, load);
    let terms: Vec<ClosedTerm> =
        words.iter().map(|path| read_term(&environment, path)).collect::<Result<_>>()?;
    environment.load_files(files)?;
    let report = environment.check_with(|meta| checks.backends(meta), &checks.options)?;
    if report.outcome != Outcome::Accepted {
        println!("modules {}", report.outcome);
        show_diagnostics(&report);
        return Ok(false);
    }
    let timeout = checks.options.timeout;
    let answer = match (question.as_str(), &terms[..]) {
        ("type", [term]) => environment.check_type(&report, term, timeout).map(Some),
        ("proof", [statement, proof]) => {
            environment.check_proof(&report, statement, proof, timeout).map(|()| None)
        }
        (_, [left, right]) => environment.check_defeq(&report, left, right, timeout).map(|()| None),
        _ => unreachable!("counted above"),
    };
    let ty = match answer {
        Ok(ty) => ty,
        Err(TermError::Environment(error)) => return Err(error.into()),
        Err(error) => {
            println!("{}", if matches!(error, TermError::Wrong(_)) { "no" } else { "no answer" });
            complain(&error);
            return Ok(false);
        }
    };
    match (ty, output) {
        (Some(ty), Some(path)) => {
            let mut text = Vec::new();
            emit_term(&ty, &mut text).map_err(failed)?;
            Output::save(&path, &text).map_err(|error| in_file(&path, error))?;
            println!("yes");
        }
        (Some(ty), None) => emit_term(&ty, &mut io::stdout().lock()).map_err(failed)?,
        (None, _) => println!("yes"),
    }
    Ok(true)
}

/// Shows a message, which may contain text from a file.
pub fn complain(message: impl Display) {
    eprintln!("llvtp: {}", printable_lines(&message.to_string()));
}

fn show_diagnostics(report: &Report) {
    for diagnostic in &report.diagnostics {
        complain(diagnostic);
    }
}

fn certificate(mut args: Args) -> Result<bool> {
    let (manifest, options) = load_options(&mut args)?;
    let allow_other_revision = args.flag("--allow-other-revision");
    let mut inputs = args.files(2)?;
    let path = inputs.pop().expect("there are at least two");
    let text = std::fs::read_to_string(&path).map_err(|error| in_file(&path, error))?;
    let certificate: Certificate = text.parse().map_err(|error| in_file(&path, error))?;
    let mut files = Files::new(&manifest, options, &inputs);
    let applies = "the certificate applies; proofs were not checked again";
    match certificate.validate(&manifest, &mut files)? {
        Ok(()) => println!("{applies}"),
        Err(error @ CertError::NotEnough { .. }) if allow_other_revision => {
            println!("{applies}\n{}", printable_lines(&error.to_string()));
        }
        Err(error) => {
            complain(&error);
            return Ok(false);
        }
    }
    Ok(true)
}

fn info(mut args: Args) -> Result<bool> {
    let (manifest, options) = load_options(&mut args)?;
    let names = args.values("--decl")?;
    let inputs = args.files(1)?;
    let mut library = Library::open();
    let mut files = Files::new(&manifest, options, &inputs);
    let mut found: Vec<Option<(String, LinkedId)>> = vec![None; names.len()];
    let mut axioms: HashMap<LinkedId, String> = HashMap::new();
    let mut sources: Vec<Meta> = Vec::new();
    let (mut parts, mut tables) = (0, [0usize; 3]);
    while let Some(Loaded { module, digests, first }) = files.next_module(&mut library)? {
        parts += 1;
        if !sources.contains(module.meta()) {
            sources.push(module.meta().clone());
        }
        let lens = [module.names().len(), module.levels().len(), module.exprs().len()];
        tables.iter_mut().zip(lens).for_each(|(total, len)| *total += len);
        for id in module.decl_ids().filter(|&id| matches!(module.decl(id), Decl::Axiom { .. })) {
            axioms.insert(first.offset(id), module.display_name(module.decl(id).name()));
        }
        let index = module.name_index();
        for (name, found) in names.iter().zip(&mut found) {
            if let Some(id) = index.find(name) {
                let digest = digests.decl(id);
                let text = format!(
                    "{} {name}\n  exact {}\n  semantic {}\n  closure {}\n  semantic-closure {}\n",
                    module.decl(id).kind(),
                    digest.exact,
                    digest.semantic,
                    digest.closure,
                    digest.semantic_closure,
                );
                *found = Some((text, first.offset(id)));
            }
        }
    }

    let mut out = BufWriter::new(io::stdout().lock());
    let mut show = || -> io::Result<()> {
        if names.is_empty() {
            writeln!(out, "module {}", library.digest(0))?;
            for meta in &sources {
                let [theory, name, version, commit, format, format_version] = [
                    &meta.theory,
                    &meta.producer_name,
                    &meta.producer_version,
                    &meta.producer_commit,
                    &meta.source_format,
                    &meta.source_version,
                ]
                .map(|text| printable(text));
                writeln!(out, "theory {theory} revision {}", meta.theory_revision)?;
                writeln!(out, "producer {name} {version} {commit}")?;
                writeln!(out, "source {format} {format_version}")?;
            }
            writeln!(out, "parts {parts}")?;
            writeln!(out, "missing imports {}", library.missing())?;
            writeln!(out, "declarations {}", library.len())?;
            writeln!(out, "constants {}", library.constant_count())?;
            let [names, levels, terms] = tables;
            return writeln!(out, "names {names}\nlevels {levels}\nterms {terms}");
        }
        for (text, id) in found.iter().flatten() {
            out.write_all(text.as_bytes())?;
            if library.missing() > 0 {
                writeln!(out, "  axioms unknown, because imports are missing")?;
                continue;
            }
            for axiom in library.axioms(*id) {
                writeln!(out, "  axiom {}", printable(&axioms[axiom]))?;
            }
        }
        Ok(())
    };
    show().map_err(failed)?;
    out.flush().map_err(failed)?;
    for (name, _) in names.iter().zip(&found).filter(|(_, found)| found.is_none()) {
        complain(format_args!("`{name}` is not declared"));
    }
    Ok(found.iter().all(Option::is_some))
}

/// The two semantic digests of each declaration.
type Declared = BTreeMap<String, [Digest; 2]>;

fn declared(
    manifest: &Manifest,
    options: LoadOptions,
    path: &str,
    strict: bool,
) -> Result<Declared> {
    let mut library = Library::open();
    // Names can share long parts in the file, but not here.
    let (limit, mut bytes) = (options.limits.memory, 0);
    let mut files = Files::new(manifest, options, [path]);
    let mut declared = Declared::new();
    while let Some(loaded) = files.next_module(&mut library)? {
        if strict {
            loaded.require_theory(manifest).map_err(|error| in_file(path, error))?;
        }
        let Loaded { module, digests, .. } = loaded;
        for id in module.decl_ids() {
            let digest = digests.decl(id);
            let name = module.display_name(module.decl(id).name());
            bytes += name.len() as u64;
            if bytes > limit {
                return Err(in_file(path, IrError::Limit { what: "memory", limit }));
            }
            declared.insert(name, [digest.semantic, digest.semantic_closure]);
        }
    }
    Ok(declared)
}

fn diff(mut args: Args) -> Result<bool> {
    let strict = args.has("--theory");
    let (manifest, mut options) = load_options(&mut args)?;
    let [old, new] = args.positional()?;
    // Both are read at the same time.
    options.limits.memory /= 2;
    let (old, new) = std::thread::scope(|scope| {
        let old = scope.spawn(|| declared(&manifest, options.clone(), &old, strict));
        let new = declared(&manifest, options.clone(), &new, strict);
        (old.join().expect("loading does not panic"), new)
    });
    let (old, new) = (old?, new?);
    let mut out = BufWriter::new(io::stdout().lock());
    let mut counts = [0usize; 5];
    let mut compare = || -> io::Result<()> {
        for (name, left) in &old {
            let Some(right) = new.get(name) else {
                counts[0] += 1;
                writeln!(out, "- {}", printable(name))?;
                continue;
            };
            if left[0] != right[0] {
                counts[2] += 1;
                writeln!(out, "! {}", printable(name))?;
            } else if left[1] != right[1] {
                counts[3] += 1;
            } else {
                counts[4] += 1;
            }
        }
        for name in new.keys().filter(|name| !old.contains_key(*name)) {
            counts[1] += 1;
            writeln!(out, "+ {}", printable(name))?;
        }
        let [removed, added, changed, affected, same] = counts;
        writeln!(out, "{removed} removed, {added} added, {changed} changed")?;
        writeln!(out, "{affected} unchanged but with changed dependencies, {same} the same")
    };
    compare().map_err(failed)?;
    out.flush().map_err(failed)?;
    Ok(counts[..4] == [0; 4])
}
