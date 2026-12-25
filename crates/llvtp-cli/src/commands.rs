use std::collections::{BTreeMap, HashMap};
use std::fmt::Display;
use std::io::{self, BufWriter, Write};
use std::time::Duration;

use llvtp_ir::{Decl, Digest, IrError, Library, LinkedId, Meta, encode};
use llvtp_kernel::{
    Backend, Backends, Certificate, CheckOptions, Files, LeanChecker, LoadError, LoadOptions,
    Loaded, Modules, Nanoda, Outcome, Output, Toolchain,
};
use llvtp_theory::{AuditOptions, Manifest, PermittedAxiom};
use llvtp4lean::Emitter;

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

/// Removes the options that say how to read files.
fn load_options(args: &mut Args) -> Result<LoadOptions> {
    let mut options = LoadOptions::default();
    if let Some(size) = args.value("--max-memory")? {
        options.limits.memory = memory_size(&size)
            .ok_or_else(|| Error::Usage("--max-memory needs a size such as 512M".into()))?;
    }
    Ok(options)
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
    let mut options = load_options(&mut args)?;
    if let Some(terms) = args.value("--module-terms")? {
        let terms = terms.parse().ok().filter(|&terms| terms > 0);
        options.module_terms =
            terms.ok_or_else(|| Error::Usage("--module-terms needs a number".into()))?;
    }
    let base = args.values("--base")?;
    let output = args.value("-o")?.ok_or_else(|| Error::Usage("import needs -o FILE".into()))?;
    let [input] = args.positional()?;

    let manifest = Manifest::lean4();
    let mut library = Library::new();
    let mut files = Files::new(&manifest, options.clone(), &base);
    while files.next_module(&mut library)?.is_some() {}
    let (base_len, base_constants) = (library.len(), library.constant_count());

    let mut out = Output::create(&output).map_err(|error| in_file(&output, error))?;
    let mut files = Files::new(&manifest, options, [&input]);
    let mut modules = 0;
    while let Some(Loaded { module, .. }) = files.next_module(&mut library)? {
        out.write_all(&encode(&module)).map_err(|error| in_file(&output, error))?;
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
    let options = load_options(&mut args)?;
    let output = args.value("-o")?;
    let inputs = args.files(1)?;
    match output {
        None => {
            let out = BufWriter::with_capacity(1 << 20, io::stdout().lock());
            write_export(options, &inputs, out)?;
        }
        Some(path) => {
            let out = Output::create(&path).map_err(|error| in_file(&path, error))?;
            let out = write_export(options, &inputs, out)?;
            out.finish().map_err(|error| in_file(&path, error))?;
        }
    }
    Ok(true)
}

fn write_export<W: Write>(options: LoadOptions, inputs: &[String], out: W) -> Result<W> {
    let manifest = Manifest::lean4();
    let limits = options.limits.clone();
    let mut library = Library::new();
    let mut files = Files::new(&manifest, options, inputs);
    let mut emitter = Emitter::new(out, &limits);
    while let Some(Loaded { module, .. }) = files.next_module(&mut library)? {
        emitter.module(&module).map_err(failed)?;
        let used = library.memory() + files.memory() + emitter.memory() + module.memory();
        if used > limits.memory {
            return Err(failed(IrError::Limit { what: "memory", limit: limits.memory }));
        }
    }
    emitter.finish().map_err(failed)
}

fn permitted_axiom(text: &str) -> Result<PermittedAxiom> {
    let (name, digest) = match text.rsplit_once('=') {
        Some((name, digest)) => {
            let digest = digest.parse().map_err(|error| Error::Usage(format!("{error}")))?;
            (name, Some(digest))
        }
        None => (text, None),
    };
    Ok(PermittedAxiom { name: name.to_owned(), digest })
}

const BACKENDS: [&str; 2] = ["leanchecker", "nanoda"];

fn check(mut args: Args) -> Result<bool> {
    let load = load_options(&mut args)?;
    let mut names = args.values("--backend")?;
    if args.flag("--cross-check") {
        names.extend(BACKENDS.map(str::to_owned));
    } else if names.is_empty() {
        names.push(BACKENDS[0].to_owned());
    }
    names.sort_unstable();
    names.dedup();
    let toolchain = args.value("--toolchain")?;
    let required = args.values("--require")?;
    let extra = args.values("--axiom")?;
    let no_defaults = args.flag("--no-default-axioms");
    let allow_other_revision = args.flag("--allow-other-revision");
    let timeout = args.value("--timeout")?;
    let output = args.value("--certificate")?;
    let inputs = args.files(1)?;

    let mut options = CheckOptions { allow_other_revision, ..CheckOptions::default() };
    if let Some(seconds) = timeout {
        let seconds = seconds.parse().ok().filter(|&seconds| seconds > 0);
        let seconds = seconds.ok_or_else(|| Error::Usage("--timeout needs a number".into()))?;
        options.timeout = Duration::from_secs(seconds);
    }
    if let Some(name) = names.iter().find(|name| !BACKENDS.contains(&name.as_str())) {
        return Err(Error::Usage(format!("unknown backend {name}")));
    }
    let manifest = Manifest::lean4();
    let mut axioms: Vec<PermittedAxiom> =
        extra.iter().map(|text| permitted_axiom(text)).collect::<Result<_>>()?;
    if !no_defaults {
        // An axiom given with a digest takes precedence over the default.
        for name in &manifest.default_axioms {
            if !axioms.iter().any(|axiom| axiom.name == *name) {
                axioms.push(PermittedAxiom { name: name.clone(), digest: None });
            }
        }
    }
    options.audit = AuditOptions { axioms: Some(axioms), required };

    let backends = |meta: &Meta| -> Result<Backends<'_>> {
        let spec = toolchain.unwrap_or_else(|| meta.producer_version.clone());
        let toolchain = Toolchain::find(&spec).map_err(failed)?;
        let start = |name: &String| -> Result<Box<dyn Backend>> {
            Ok(match name.as_str() {
                "nanoda" => Box::new(Nanoda::new(toolchain.clone()).map_err(failed)?),
                _ => Box::new(LeanChecker::new(toolchain.clone()).map_err(failed)?),
            })
        };
        names.iter().map(start).collect()
    };
    let limits = load.limits.clone();
    let mut files = Files::new(&manifest, load, &inputs);
    let report = llvtp_kernel::check(&manifest, &limits, &mut files, backends, &options)?;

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
            let (name, digest, uses) = (&axiom.name, axiom.digest, axiom.dependents);
            println!("axiom {name} {digest} ({status}; {uses} dependents)");
        }
    }
    for diagnostic in &report.diagnostics {
        eprintln!("llvtp: {diagnostic}");
    }
    if let (Some(path), Some(certificate)) = (output, &report.certificate) {
        Output::save(&path, certificate.to_string().as_bytes())
            .map_err(|error| in_file(&path, error))?;
    }
    Ok(report.outcome == Outcome::Accepted)
}

fn certificate(mut args: Args) -> Result<bool> {
    let options = load_options(&mut args)?;
    let mut inputs = args.files(2)?;
    let path = inputs.pop().expect("there are at least two");
    let text = std::fs::read_to_string(&path).map_err(|error| in_file(&path, error))?;
    let certificate: Certificate = text.parse().map_err(|error| in_file(&path, error))?;
    let manifest = Manifest::lean4();
    let mut files = Files::new(&manifest, options, &inputs);
    match certificate.validate(&manifest, &mut files)? {
        Ok(()) => {
            println!("the certificate applies; proofs were not checked again");
            if !certificate.covers_own_revision(&manifest) {
                println!("none of its checkers implements revision {}", certificate.revision);
            }
            Ok(true)
        }
        Err(error) => {
            eprintln!("llvtp: {error}");
            Ok(false)
        }
    }
}

fn info(mut args: Args) -> Result<bool> {
    let options = load_options(&mut args)?;
    let names = args.values("--decl")?;
    let inputs = args.files(1)?;
    let manifest = Manifest::lean4();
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
                let (name, version) = (&meta.producer_name, &meta.producer_version);
                writeln!(out, "theory {} revision {}", meta.theory, meta.theory_revision)?;
                writeln!(out, "producer {name} {version} {}", meta.producer_commit)?;
                writeln!(out, "source {} {}", meta.source_format, meta.source_version)?;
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
                writeln!(out, "  axiom {}", axioms[axiom])?;
            }
        }
        Ok(())
    };
    show().map_err(failed)?;
    out.flush().map_err(failed)?;
    for (name, _) in names.iter().zip(&found).filter(|(_, found)| found.is_none()) {
        eprintln!("llvtp: `{name}` is not declared");
    }
    Ok(found.iter().all(Option::is_some))
}

/// The two semantic digests of each declaration.
type Declared = BTreeMap<String, [Digest; 2]>;

fn declared(options: LoadOptions, path: &str) -> Result<Declared> {
    let manifest = Manifest::lean4();
    let mut library = Library::open();
    let mut files = Files::new(&manifest, options, [path]);
    let mut declared = Declared::new();
    while let Some(Loaded { module, digests, .. }) = files.next_module(&mut library)? {
        for id in module.decl_ids() {
            let digest = digests.decl(id);
            let name = module.display_name(module.decl(id).name());
            declared.insert(name, [digest.semantic, digest.semantic_closure]);
        }
    }
    Ok(declared)
}

fn diff(mut args: Args) -> Result<bool> {
    let mut options = load_options(&mut args)?;
    let [old, new] = args.positional()?;
    // Both are read at the same time.
    options.limits.memory /= 2;
    let (old, new) = std::thread::scope(|scope| {
        let old = scope.spawn(|| declared(options.clone(), &old));
        let new = declared(options.clone(), &new);
        (old.join().expect("loading does not panic"), new)
    });
    let (old, new) = (old?, new?);
    let mut out = BufWriter::new(io::stdout().lock());
    let mut counts = [0usize; 5];
    let mut compare = || -> io::Result<()> {
        for (name, left) in &old {
            let Some(right) = new.get(name) else {
                counts[0] += 1;
                writeln!(out, "- {name}")?;
                continue;
            };
            if left[0] != right[0] {
                counts[2] += 1;
                writeln!(out, "! {name}")?;
            } else if left[1] != right[1] {
                counts[3] += 1;
            } else {
                counts[4] += 1;
            }
        }
        for name in new.keys().filter(|name| !old.contains_key(*name)) {
            counts[1] += 1;
            writeln!(out, "+ {name}")?;
        }
        let [removed, added, changed, affected, same] = counts;
        writeln!(out, "{removed} removed, {added} added, {changed} changed")?;
        writeln!(out, "{affected} unchanged but with changed dependencies, {same} the same")
    };
    compare().map_err(failed)?;
    out.flush().map_err(failed)?;
    Ok(counts[..4] == [0; 4])
}
