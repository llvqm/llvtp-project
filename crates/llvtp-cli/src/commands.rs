use std::collections::BTreeMap;
use std::fmt::Display;
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::time::Duration;

use llvtp_ir::{DeclId, Limits, encode};
use llvtp_kernel::{
    Backend, Certificate, CheckOptions, Environment, LeanChecker, Loaded, Nanoda, Outcome,
    Toolchain,
};
use llvtp_theory::{AuditOptions, Manifest, PermittedAxiom};

use crate::args::Args;

pub enum Error {
    Usage(String),
    Failed(String),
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

/// Loads a container or an export, told apart by the first byte.
fn load(path: &str) -> Result<Environment> {
    let mut environment = Environment::new(Manifest::lean4(), Limits::default());
    let context = |error: &dyn Display| Error::Failed(format!("{path}: {error}"));
    if path == "-" {
        let input = io::stdin().lock();
        environment.load_lean_export(input).map_err(|error| context(&error))?;
        return Ok(environment);
    }
    let file = File::open(path).map_err(|error| context(&error))?;
    let mut file = BufReader::with_capacity(1 << 20, file);
    let is_export = file.fill_buf().map_err(|error| context(&error))?.first() == Some(&b'{');
    let loaded = if is_export {
        environment.load_lean_export(file)
    } else {
        drop(file);
        let bytes = std::fs::read(path).map_err(|error| context(&error))?;
        environment.load_container(&bytes)
    };
    loaded.map_err(|error| context(&error))?;
    Ok(environment)
}

fn loaded(environment: &Environment) -> &Loaded {
    environment.loaded().expect("`load` only returns environments with a module")
}

fn save(path: &str, bytes: &[u8]) -> Result<()> {
    std::fs::write(path, bytes).map_err(|error| Error::Failed(format!("{path}: {error}")))
}

fn import(mut args: Args) -> Result<bool> {
    let output = args.value("-o")?.ok_or_else(|| Error::Usage("import needs -o FILE".into()))?;
    let [input] = args.positional()?;
    let environment = load(&input)?;
    let Loaded { module, digests, .. } = loaded(&environment);
    save(&output, &encode(module))?;
    println!("module {}", digests.module());
    println!("constants {}", module.constant_count());
    Ok(true)
}

fn export(mut args: Args) -> Result<bool> {
    let output = args.value("-o")?;
    let [input] = args.positional()?;
    let environment = load(&input)?;
    let module = &loaded(&environment).module;
    let write = |out: &mut dyn Write| {
        let mut out = BufWriter::with_capacity(1 << 20, out);
        llvtp4lean::emit(module, &mut out).map_err(failed)?;
        out.flush().map_err(failed)
    };
    match output {
        None => write(&mut io::stdout().lock())?,
        Some(path) => {
            let mut file =
                File::create(&path).map_err(|error| Error::Failed(format!("{path}: {error}")))?;
            write(&mut file)?;
        }
    }
    Ok(true)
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

fn check(mut args: Args) -> Result<bool> {
    let mut names = args.values("--backend")?;
    if args.flag("--cross-check") {
        names.extend(["leanchecker".to_owned(), "nanoda".to_owned()]);
    } else if names.is_empty() {
        names.push("leanchecker".to_owned());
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
    let [input] = args.positional()?;

    let mut options = CheckOptions { allow_other_revision, ..CheckOptions::default() };
    if let Some(seconds) = timeout {
        let seconds = seconds.parse().ok().filter(|&seconds| seconds > 0);
        let seconds = seconds.ok_or_else(|| Error::Usage("--timeout needs a number".into()))?;
        options.timeout = Duration::from_secs(seconds);
    }
    let environment = load(&input)?;
    let mut axioms: Vec<PermittedAxiom> =
        extra.iter().map(|text| permitted_axiom(text)).collect::<Result<_>>()?;
    if !no_defaults {
        // An axiom given with a digest takes precedence over the default.
        for name in &environment.manifest().default_axioms {
            if !axioms.iter().any(|axiom| axiom.name == *name) {
                axioms.push(PermittedAxiom { name: name.clone(), digest: None });
            }
        }
    }
    options.audit = AuditOptions { axioms: Some(axioms), required };

    let module = &loaded(&environment).module;
    let spec = toolchain.unwrap_or_else(|| module.meta().producer_version.clone());
    let toolchain = Toolchain::find(&spec).map_err(failed)?;
    let mut backends: Vec<Box<dyn Backend>> = Vec::new();
    for name in &names {
        backends.push(match name.as_str() {
            "leanchecker" => Box::new(LeanChecker::new(toolchain.clone()).map_err(failed)?),
            "nanoda" => Box::new(Nanoda::new(toolchain.clone()).map_err(failed)?),
            other => return Err(Error::Usage(format!("unknown backend {other}"))),
        });
    }
    let backends: Vec<&dyn Backend> = backends.iter().map(AsRef::as_ref).collect();
    let report = environment.check(&backends, &options).map_err(failed)?;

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
        save(&path, certificate.to_string().as_bytes())?;
    }
    Ok(report.outcome == Outcome::Accepted)
}

fn certificate(args: Args) -> Result<bool> {
    let [input, certificate] = args.positional()?;
    let environment = load(&input)?;
    let text = std::fs::read_to_string(&certificate)
        .map_err(|error| Error::Failed(format!("{certificate}: {error}")))?;
    let certificate: Certificate =
        text.parse().map_err(|error| Error::Failed(format!("{certificate}: {error}")))?;
    let Loaded { module, digests, .. } = loaded(&environment);
    match certificate.validate(environment.manifest(), module, digests) {
        Ok(()) => {
            println!("the certificate applies; proofs were not checked again");
            Ok(true)
        }
        Err(error) => {
            eprintln!("llvtp: {error}");
            Ok(false)
        }
    }
}

fn info(mut args: Args) -> Result<bool> {
    let names = args.values("--decl")?;
    let [input] = args.positional()?;
    let environment = load(&input)?;
    let Loaded { module, digests, .. } = loaded(&environment);
    let mut out = BufWriter::new(io::stdout().lock());
    let mut found_all = true;
    let mut show = || -> io::Result<()> {
        if names.is_empty() {
            let meta = module.meta();
            writeln!(out, "module {}", digests.module())?;
            writeln!(out, "theory {} revision {}", meta.theory, meta.theory_revision)?;
            let (name, version) = (&meta.producer_name, &meta.producer_version);
            writeln!(out, "producer {name} {version} {}", meta.producer_commit)?;
            writeln!(out, "source {} {}", meta.source_format, meta.source_version)?;
            writeln!(out, "declarations {}", module.decls().len())?;
            writeln!(out, "constants {}", module.constant_count())?;
            writeln!(out, "names {}", module.names().len())?;
            writeln!(out, "levels {}", module.levels().len())?;
            writeln!(out, "terms {}", module.exprs().len())?;
            return Ok(());
        }
        let index = module.name_index();
        for name in &names {
            let Some(id) = index.find(name) else {
                eprintln!("llvtp: `{name}` is not declared");
                found_all = false;
                continue;
            };
            let (decl, digest) = (module.decl(id), digests.decl(id));
            writeln!(out, "{} {name}", decl.kind())?;
            writeln!(out, "  exact {}", digest.exact)?;
            writeln!(out, "  semantic {}", digest.semantic)?;
            writeln!(out, "  closure {}", digest.closure)?;
            writeln!(out, "  semantic-closure {}", digest.semantic_closure)?;
            for axiom in digests.axioms(id) {
                writeln!(out, "  axiom {}", module.display_name(module.decl(*axiom).name()))?;
            }
        }
        Ok(())
    };
    show().map_err(failed)?;
    out.flush().map_err(failed)?;
    Ok(found_all)
}

fn diff(args: Args) -> Result<bool> {
    let [old, new] = args.positional()?;
    let (old, new) = std::thread::scope(|scope| {
        let old = scope.spawn(|| load(&old));
        let new = load(&new);
        (old.join().expect("loading does not panic"), new)
    });
    let (old, new) = (old?, new?);
    let (old, new) = (loaded(&old), loaded(&new));
    let by_name = |loaded: &Loaded| -> BTreeMap<String, DeclId> {
        let module = &loaded.module;
        module.decl_ids().map(|id| (module.display_name(module.decl(id).name()), id)).collect()
    };
    let (old_names, new_names) = (by_name(old), by_name(new));
    let mut out = BufWriter::new(io::stdout().lock());
    let mut counts = [0usize; 5];
    let mut compare = || -> io::Result<()> {
        for (name, old_id) in &old_names {
            let Some(new_id) = new_names.get(name) else {
                counts[0] += 1;
                writeln!(out, "- {name}")?;
                continue;
            };
            let (left, right) = (old.digests.decl(*old_id), new.digests.decl(*new_id));
            if left.semantic != right.semantic {
                counts[2] += 1;
                writeln!(out, "! {name}")?;
            } else if left.semantic_closure != right.semantic_closure {
                counts[3] += 1;
            } else {
                counts[4] += 1;
            }
        }
        for name in new_names.keys().filter(|name| !old_names.contains_key(*name)) {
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
