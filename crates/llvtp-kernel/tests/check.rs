use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use llvtp_ir::{
    BinderInfo, Constructor, Decl, Expr, ExprId, Head, InductiveBlock, InductiveType, IrError,
    LevelId, Library, Limits, Meta, Module, ModuleBuilder, ModuleDigests, Name, NameId, Recursor,
    encode,
};
use llvtp_kernel::{
    Backend, Capabilities, CertError, Certificate, CheckOptions, Choice, EnvError, Environment,
    Files, Input, Job, LeanChecker, LeanExport, LoadError, LoadOptions, Loaded, Modules, Nanoda,
    Native, Outcome, Output, Report, Toolchain, Verdict,
};
use llvtp_theory::{AuditOptions, Manifest, PermittedAxiom, Revocation};

fn source(name: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    std::fs::read_to_string(dir.join(format!("{name}.ndjson"))).unwrap()
}

fn environment_with(manifest: Manifest, text: &str) -> Environment {
    let mut environment = Environment::new(manifest, LoadOptions::default());
    environment.load_lean_export(text.as_bytes()).unwrap();
    environment
}

/// Divides an export into modules of about 100 terms.
fn divided(text: &str) -> Environment {
    let options = LoadOptions { module_terms: 100, ..LoadOptions::default() };
    let mut environment = Environment::new(Manifest::lean4(), options);
    environment.load_lean_export(text.as_bytes()).unwrap();
    environment
}

fn modules(environment: &Environment) -> Vec<Loaded> {
    let mut bytes = Vec::new();
    environment.write_containers(&mut bytes).unwrap();
    let mut input = Input::containers(&LoadOptions::default(), &bytes[..]);
    let mut library = Library::new();
    std::iter::from_fn(|| input.next_module(&mut library).unwrap()).collect()
}

/// What was recorded when ABI 1.0 was frozen.
fn record(name: &str) -> Vec<u8> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/abi/1.0");
    std::fs::read(dir.join(name)).unwrap()
}

fn written(environment: &Environment) -> Vec<u8> {
    let mut bytes = Vec::new();
    environment.write_containers(&mut bytes).unwrap();
    bytes
}

fn environment(name: &str) -> Environment {
    environment_with(Manifest::lean4(), &source(name))
}

/// A checker with a fixed answer.
struct Fake {
    id: &'static str,
    version: &'static str,
    verdict: Verdict,
    calls: AtomicUsize,
    expected_limits: Option<Limits>,
}

impl Fake {
    /// Passes for the `leanchecker` that implements revision 3.
    fn new(verdict: Verdict) -> Self {
        Self::of("leanchecker", "4.37.0+8ace68f13a4e", verdict)
    }

    fn of(id: &'static str, version: &'static str, verdict: Verdict) -> Self {
        Self { id, version, verdict, calls: AtomicUsize::new(0), expected_limits: None }
    }
}

impl Backend for Fake {
    fn id(&self) -> &str {
        self.id
    }
    fn version(&self) -> &str {
        self.version
    }
    fn capabilities(&self) -> Capabilities {
        Capabilities::default()
    }
    fn check(&self, job: &Job<'_>, _: u32) -> Verdict {
        if let Some(expected) = &self.expected_limits {
            assert_eq!(job.limits(), expected);
        }
        self.calls.fetch_add(1, Ordering::Relaxed);
        self.verdict.clone()
    }
}

fn run(environment: &Environment, backends: &[&dyn Backend], options: &CheckOptions) -> Report {
    let report = environment.check(backends, options).unwrap();
    let accepted = report.outcome == Outcome::Accepted;
    assert_eq!(report.certificate.is_some(), accepted);
    assert_eq!(report.diagnostics.is_empty(), accepted, "{:?}", report.diagnostics);
    report
}

fn options(audit: AuditOptions) -> CheckOptions {
    CheckOptions { audit, ..CheckOptions::default() }
}

#[test]
fn jobs_keep_the_environments_limits() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/abi/1.1");
    for (theory, version) in [("rocq", "9.3.1"), ("agda", "2.9.0")] {
        let bytes = std::fs::read(dir.join(format!("{theory}-transport.llvtp"))).unwrap();
        let mut backend = Fake::of(theory, version, Verdict::Accepted);
        for memory in [1 << 20, 4 << 30] {
            let limits = Limits { memory, exprs: 4096, ..Limits::default() };
            backend.expected_limits = Some(limits.clone());
            let options = LoadOptions { limits, ..LoadOptions::default() };
            let mut env = Environment::new(Manifest::builtin(theory).unwrap(), options);
            env.load_containers_for_theory(bytes.as_slice()).unwrap();
            assert_eq!(run(&env, &[&backend], &CheckOptions::default()).outcome, Outcome::Accepted);
        }
    }
}

#[test]
fn verdicts_are_combined_cautiously() {
    let environment = environment("core-4.37.0");
    let accept = Fake::new(Verdict::Accepted);
    let reject = Fake::new(Verdict::Rejected("no".into()));
    let unsure = Fake::new(Verdict::Inconclusive("?".into()));
    let cases: [(&[&dyn Backend], Outcome); 8] = [
        (&[], Outcome::Unsupported),
        (&[&accept], Outcome::Accepted),
        (&[&accept, &accept], Outcome::Accepted),
        (&[&reject], Outcome::Rejected),
        (&[&unsure], Outcome::Inconclusive),
        (&[&accept, &reject], Outcome::Disagreement),
        (&[&accept, &unsure], Outcome::Inconclusive),
        (&[&reject, &unsure], Outcome::Rejected),
    ];
    for (backends, expected) in cases {
        assert_eq!(run(&environment, backends, &CheckOptions::default()).outcome, expected);
    }
}

#[test]
fn forgeries_never_reach_a_checker() {
    for (name, constant) in [("forged-nat-add", "`Nat.add`"), ("forged-propext", "`propext`")] {
        let accept = Fake::new(Verdict::Accepted);
        // Division into modules hides nothing from the audit.
        let divided = divided(&source(name));
        assert!(modules(&divided).len() > 1);
        for environment in [environment(name), divided] {
            let report = run(&environment, &[&accept], &CheckOptions::default());
            assert_eq!(report.outcome, Outcome::Refused);
            assert!(report.diagnostics[0].contains(constant), "{:?}", report.diagnostics);
            assert_eq!(accept.calls.load(Ordering::Relaxed), 0);
        }
    }
}

/// A module with one axiom, and with metadata that says whatever is wanted.
fn labelled(change: impl FnOnce(&mut Meta)) -> Environment {
    let first = source("core-4.37.0").lines().next().unwrap().to_owned() + "\n";
    let mut meta = modules(&environment_with(Manifest::lean4(), &first))[0].module.meta().clone();
    change(&mut meta);
    let mut builder = ModuleBuilder::new(Limits::default());
    let prop = builder.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let text = builder.string("p").unwrap();
    let name = builder.name(Name::Str(NameId::ANONYMOUS, text)).unwrap();
    // `∀ p : Prop, Prop`
    let ty = builder.expr(Expr::Pi { name, info: BinderInfo::Default, ty: prop, body: prop });
    let head = Head { name, level_params: Box::new([]), ty: ty.unwrap() };
    builder.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    environment.load_containers(&encode(&builder.finish(meta))[..]).unwrap();
    environment
}

/// Starting a checker of the release that a file names means starting a program, so
/// the file must not choose which.
#[test]
fn files_do_not_choose_programs() {
    let calls = AtomicUsize::new(0);
    let check = |environment: &Environment| {
        calls.store(0, Ordering::Relaxed);
        let backends = |meta: &Meta| {
            calls.fetch_add(1, Ordering::Relaxed);
            assert_eq!(Choice::new(None, meta), Choice::Release(&meta.producer_version));
            assert_eq!(Choice::new(Some("x/y"), meta), Choice::Given("x/y"));
            let accept = Fake::new(Verdict::Accepted);
            Ok::<_, EnvError>(vec![Box::new(accept) as Box<dyn Backend>])
        };
        let report = environment.check_with(backends, &CheckOptions::default()).unwrap();
        (report.outcome, calls.load(Ordering::Relaxed))
    };
    assert_eq!(check(&labelled(|_| ())), (Outcome::Accepted, 1));
    let changes: [fn(&mut Meta); 7] = [
        |meta| meta.producer_version = "4.37.9".into(),
        |meta| meta.producer_version = "/tmp/lean".into(),
        |meta| meta.producer_version = "../lean".into(),
        |meta| meta.producer_name = "other".into(),
        |meta| meta.producer_commit = "0".repeat(40),
        |meta| meta.theory_revision = 1,
        |meta| meta.theory = "other".into(),
    ];
    for change in changes {
        let environment = labelled(change);
        assert_eq!(check(&environment), (Outcome::Refused, 0));
    }

    // Even if it were asked, a release is never looked for at a path.
    for version in ["/tmp/lean", "../lean", "4.37.0/../x", "4.37.0 ", "", "v4.37.0", "~"] {
        let error = Toolchain::release(version).unwrap_err();
        assert!(error.to_string().contains("not a version"), "{error}");
    }
}

/// With the way in which the command line and the C interface choose checkers.
#[cfg(unix)]
#[test]
fn directories_are_only_taken_from_the_user() {
    use std::os::unix::fs::PermissionsExt;

    let dir = llvtp4lean::TempDir::new().unwrap();
    std::fs::create_dir(dir.path().join("bin")).unwrap();
    let started = dir.path().join("started");
    for program in ["lean", "leanchecker", "leanexport", "nanoda_bin"] {
        let path = dir.path().join("bin").join(program);
        std::fs::write(&path, format!("#!/bin/sh\ntouch '{}'\n", started.display())).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let path = dir.path().to_str().unwrap().to_owned();
    let check = |environment: &Environment, given: Option<&str>| {
        let backends =
            |meta: &Meta| Ok(llvtp_kernel::backends(["leanchecker"], Choice::new(given, meta))?);
        environment.check_with::<Box<dyn std::error::Error>>(backends, &CheckOptions::default())
    };
    let report = check(&labelled(|meta| meta.producer_version = path.clone()), None).unwrap();
    assert_eq!(report.outcome, Outcome::Refused);
    assert!(!started.exists(), "the file started a program");
    // It is no toolchain, but the user asked for it. Linux does not start a program while
    // a process has it open for writing, and that can be one that another test starts.
    for _ in 0..100 {
        check(&labelled(|_| ()), Some(&path)).unwrap_err();
        if started.exists() {
            return;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    panic!("the program was not started");
}

#[test]
fn axioms_are_judged_by_use_and_statement() {
    let environment = environment("core-4.37.0");
    let accept = Fake::new(Verdict::Accepted);
    let check = |axioms: Option<Vec<PermittedAxiom>>, required: &[&str]| {
        let required = required.iter().map(|&name| name.to_owned()).collect();
        run(&environment, &[&accept], &options(AuditOptions { axioms, required }))
    };
    let axiom = |name: &str| PermittedAxiom { name: name.into(), digest: None };

    // `sorryAx` is declared, but nothing depends on it.
    let report = check(None, &["funext"]);
    assert_eq!(report.outcome, Outcome::Accepted);
    let audit = report.audit.unwrap();
    let sorry = audit.axioms.iter().find(|axiom| axiom.name == "sorryAx").unwrap();
    assert!(!sorry.permitted && sorry.dependents == 0);
    // Asking for it is another matter.
    assert_eq!(check(None, &["sorryAx"]).outcome, Outcome::Refused);
    assert_eq!(check(Some(vec![axiom("sorryAx")]), &["sorryAx"]).outcome, Outcome::Refused);
    assert_eq!(check(None, &["Nat.missing"]).outcome, Outcome::Refused);

    // `funext` needs `Quot.sound` and `List.map_id` needs `propext`.
    let report = check(Some(vec![axiom("propext")]), &[]);
    assert_eq!(report.outcome, Outcome::Refused);
    assert_eq!(report.diagnostics.len(), 1);
    assert!(report.diagnostics[0].contains("`Quot.sound`"));
    assert_eq!(check(Some(vec![]), &[]).diagnostics.len(), 2);
    let both = vec![axiom("propext"), axiom("Quot.sound")];
    assert_eq!(check(Some(both.clone()), &[]).outcome, Outcome::Accepted);

    // An explicit digest replaces the theory's pin.
    let other = Some(environment.library().digest(0));
    let mut wrong = both.clone();
    wrong[0].digest = other;
    assert_eq!(check(Some(wrong), &[]).outcome, Outcome::Refused);

    // If an axiom is given more than once, the order makes no difference, and no
    // digest is dropped.
    let right = audit.axioms.iter().find(|axiom| axiom.name == "propext").unwrap().digest;
    let right = Some(right);
    for (digests, expected) in [
        ([None, None], Outcome::Accepted),
        ([None, right], Outcome::Accepted),
        ([right, right], Outcome::Accepted),
        ([None, other], Outcome::Refused),
        ([right, other], Outcome::Refused),
    ] {
        for order in [[0, 1], [1, 0]] {
            let mut axioms = both.clone();
            axioms[0].digest = digests[order[0]];
            axioms.push(PermittedAxiom { digest: digests[order[1]], ..axiom("propext") });
            assert_eq!(check(Some(axioms), &[]).outcome, expected, "{digests:?}");
        }
    }
}

/// Adds axioms with these names, and a definition that uses each.
fn with_axioms(text: &str, names: &[&str]) -> String {
    let last = |key: &str| {
        let number = |line: &str| {
            let (_, rest) = line.split_once(key)?;
            rest[..rest.find([',', '}'])?].parse::<u32>().ok()
        };
        text.lines().filter_map(number).max().unwrap()
    };
    let (mut name, mut term) = (last("\"in\":"), last("\"ie\":") + 1);
    let prop = term;
    let mut text = format!("{text}{{\"ie\":{prop},\"sort\":0}}\n");
    for axiom in names {
        (name, term) = (name + 2, term + 1);
        let (own, user) = (name - 1, name);
        text += &format!(
            r#"{{"in":{own},"str":{{"pre":0,"str":"{axiom}"}}}}
{{"in":{user},"str":{{"pre":{own},"str":"user"}}}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{own},"type":{prop}}}}}
{{"const":{{"name":{own},"us":[]}},"ie":{term}}}
{{"def":{{"all":[{user}],"hints":"opaque","levelParams":[],"name":{user},"safety":"safe","type":{prop},"value":{term}}}}}
"#
        );
    }
    text
}

/// nanoda is told the names of the permitted axioms in another way than LLVTP shows them.
#[test]
fn axioms_can_have_any_name() {
    let names = ["plain", "with space", "one.part", "a=b", "é", "»", "1"];
    let shown = ["plain", "«with space»", "«one.part»", "a=b", "é"];
    for version in ["4.35.0", "4.36.0", "4.37.0"] {
        let Some((lean, nanoda)) = real_backends(version) else { continue };
        let text = with_axioms(&source(&format!("core-{version}")), &names);
        let environment = environment_with(Manifest::lean4(), &text);
        let checkers: [&dyn Backend; 3] = [&lean, &Native, &nanoda];
        let report = run(&environment, &checkers, &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Refused);
        assert_eq!(report.diagnostics.len(), names.len());
        let found: Vec<String> = (modules(&environment).iter())
            .flat_map(|loaded| {
                let module = &loaded.module;
                let axioms = module.decl_ids().map(|id| module.decl(id));
                let axioms = axioms.filter(|decl| matches!(decl, Decl::Axiom { .. }));
                axioms.map(|decl| module.display_name(decl.name())).collect::<Vec<_>>()
            })
            .filter(|name| name != "sorryAx")
            .collect();
        assert!(shown.iter().all(|name| found.iter().any(|found| found == name)), "{found:?}");
        let permit = |name: &String| PermittedAxiom { name: name.clone(), digest: None };
        let axioms: Vec<PermittedAxiom> = found.iter().map(permit).collect();
        let audit = |axioms| options(AuditOptions { axioms: Some(axioms), required: vec![] });
        let report = run(&environment, &checkers, &audit(axioms.clone()));
        assert_eq!((report.outcome, report.checkers.len()), (Outcome::Accepted, 3));
        // For the audit, `one.part` and `«one.part»` are different names.
        let mut other = axioms;
        other.iter_mut().find(|axiom| axiom.name == "«one.part»").unwrap().name = "one.part".into();
        let report = run(&environment, &checkers, &audit(other));
        assert_eq!(report.outcome, Outcome::Refused);
    }
}

#[test]
fn audits_look_at_the_whole_module() {
    let accept = Fake::new(Verdict::Accepted);
    let refused = |manifest: Manifest, text: &str, reason: &str| {
        let environment = environment_with(manifest, text);
        let report = run(&environment, &[&accept], &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Refused);
        assert!(
            report.diagnostics.iter().any(|line| line.contains(reason)),
            "{reason}: {report:?}"
        );
    };
    let core = source("core-4.37.0");
    let meta = format!("{}\n", core.lines().next().unwrap());
    refused(Manifest::lean4(), &meta, "nothing is declared");
    let marked = core.replacen("\"safety\":\"safe\"", "\"safety\":\"unsafe\"", 1);
    refused(Manifest::lean4(), &marked, "unsafe or partial");
    let mut narrow = Manifest::lean4();
    narrow.terms.retain(|term| term != "let");
    refused(narrow, &core, "no `let` terms");
    let mut narrow = Manifest::lean4();
    narrow.declarations.retain(|decl| decl != "opaque");
    refused(narrow, &core, "`Lean.opaqueId`");
}

/// Lean's checker computes these values without comparing them, so nothing but
/// the audit would notice.
#[test]
fn audits_compare_what_is_stored_about_types() {
    let accept = Fake::new(Verdict::Accepted);
    let relaxed = CheckOptions { allow_other_revision: true, ..CheckOptions::default() };
    let source = source("witness-acc-intro");
    let outcome =
        |text: &str| run(&environment_with(Manifest::lean4(), text), &[&accept], &relaxed);
    assert_eq!(outcome(&source).outcome, Outcome::Accepted);

    // `Acc` is recursive and reflexive and has one index.
    let acc = source.lines().find(|line| line.contains("\"isReflexive\":true")).unwrap();
    let (rest, types) = acc.split_once("\"types\":").unwrap();
    for (value, wrong) in [
        ("\"isRec\":true", "\"isRec\":false"),
        ("\"isReflexive\":true", "\"isReflexive\":false"),
        ("\"numIndices\":1", "\"numIndices\":0"),
        ("\"numNested\":0", "\"numNested\":1"),
    ] {
        assert!(types.contains(value), "{types}");
        let changed = format!("{rest}\"types\":{}", types.replace(value, wrong));
        let report = outcome(&source.replace(acc, &changed));
        assert_eq!(report.outcome, Outcome::Refused, "{wrong}");
        assert!(report.diagnostics[0].contains("the type `Acc`"), "{:?}", report.diagnostics);
    }
}

/// A type can be reflexive because of a type that it is nested in, which may be in
/// another module.
#[test]
fn audits_find_out_whether_nested_types_are_reflexive() {
    let accept = Fake::new(Verdict::Accepted);
    let outcome = |environment: &Environment| {
        run(environment, &[&accept], &CheckOptions::default()).outcome == Outcome::Accepted
    };
    let is_type = |line: &&str| line.starts_with("{\"inductive\"");
    let mut found = [0; 2];
    for (name, prefix) in [("nested-4.37.0", ""), ("rules-4.37.0", "\"numNested\":")] {
        let source = source(name);
        assert!(outcome(&environment_with(Manifest::lean4(), &source)));
        assert!(outcome(&divided(&source)));
        let types = source.lines().filter(is_type);
        // Those of the rules that are nested, and all of the others.
        let types = types.filter(|line| !line.contains(&format!("{prefix}0")) || prefix.is_empty());
        for line in types {
            // What follows only makes the test slower.
            let end = source.find(line).unwrap() + line.len();
            let start = &source[..end - line.len()];
            for (at, value) in line.match_indices("\"isReflexive\":") {
                let (before, after) = line.split_at(at + value.len());
                let is_reflexive = after.starts_with("true");
                let rest = after.trim_start_matches(char::is_alphabetic);
                let changed = format!("{start}{before}{}{rest}\n", !is_reflexive);
                for environment in
                    [environment_with(Manifest::lean4(), &changed), divided(&changed)]
                {
                    let calls = accept.calls.load(Ordering::Relaxed);
                    let report = run(&environment, &[&accept], &CheckOptions::default());
                    assert_eq!(report.outcome, Outcome::Refused, "{name}: {line}");
                    let reason = "what is stored about the type";
                    assert!(report.diagnostics[0].contains(reason), "{:?}", report.diagnostics);
                    assert_eq!(accept.calls.load(Ordering::Relaxed), calls);
                }
                found[usize::from(is_reflexive)] += 1;
            }
        }
    }
    assert!(found[0] > 5 && found[1] > 5, "{found:?}");
}

/// Nor does any checker need `Eq` to come before `Quot`, whose type does not mention it.
#[test]
fn quotients_can_come_before_equality() {
    for version in ["4.35.0", "4.36.0", "4.37.0"] {
        let core = source(&format!("core-{version}"));
        let kinds = ["axiom", "def", "thm", "opaque", "quot", "inductive"];
        let is_decl =
            |line: &str| kinds.iter().any(|kind| line.starts_with(&format!("{{\"{kind}\"")));
        let quot = core.lines().position(|line| line.starts_with("{\"quot\"")).unwrap();
        let first: String = (core.lines().take(quot + 1).enumerate())
            .filter(|(at, line)| *at == quot || !is_decl(line))
            .map(|(_, line)| format!("{line}\n"))
            .collect();
        let alone = environment_with(Manifest::lean4(), &first);
        let mut environment = environment_with(Manifest::lean4(), &first);
        environment.load_lean_export(core.as_bytes()).unwrap();
        let loaded = modules(&environment);
        assert_eq!((loaded.len(), loaded[0].module.decls().len()), (2, 1));

        let strict = CheckOptions::default();
        assert_eq!(run(&environment, &[&Native], &strict).outcome, Outcome::Accepted);
        assert_eq!(run(&alone, &[&Native], &strict).outcome, Outcome::Rejected);
        let Some((lean, nanoda)) = real_backends(version) else { return };
        let report = run(&environment, &[&lean, &Native, &nanoda], &strict);
        assert_eq!(report.outcome, Outcome::Accepted, "{version}");
        assert_eq!(run(&alone, &[&lean], &strict).outcome, Outcome::Rejected);
    }
}

/// Lean's checker takes the parameters of a block from one of its types, and does not
/// look at what the others say.
#[test]
fn audits_compare_the_parts_of_a_block() {
    let accept = Fake::new(Verdict::Accepted);
    let source = source("rules-4.37.0");
    let (line, block) = (source.lines().filter(|line| line.contains("\"inductive\"")))
        .map(|line| (line, serde_json::from_str::<serde_json::Value>(line).unwrap()))
        .find(|(_, block)| block["inductive"]["types"].as_array().unwrap().len() == 2)
        .unwrap();
    let whole = environment_with(Manifest::lean4(), &source);
    let certificate = run(&whole, &[&accept], &CheckOptions::default()).certificate.unwrap();
    let own = block["inductive"]["types"][0]["name"].clone();

    let one = || serde_json::json!(1);
    for (path, value) in [
        ("types/0/levelParams", serde_json::json!([own])),
        ("types/1/levelParams", serde_json::json!([own])),
        ("types/0/numParams", one()),
        ("types/1/numParams", one()),
        ("types/0/all", serde_json::json!([own])),
        ("types/1/all", serde_json::json!([own])),
        ("types/1/all", serde_json::json!([own, own])),
        ("ctors/0/levelParams", serde_json::json!([own])),
        ("ctors/0/numParams", one()),
        ("ctors/0/numFields", one()),
        ("ctors/0/cidx", one()),
        ("recs/0/numParams", one()),
        ("recs/1/all", serde_json::json!([own])),
        ("recs/1/levelParams", serde_json::json!([1, 2, 3])),
    ] {
        let mut changed = block.clone();
        let part = changed.pointer_mut(&format!("/inductive/{path}")).unwrap();
        assert_ne!(*part, value, "{path}");
        *part = value;
        let changed = source.replace(line, &changed.to_string());
        let environment = environment_with(Manifest::lean4(), &changed);
        let calls = accept.calls.load(Ordering::Relaxed);
        let report = run(&environment, &[&accept], &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Refused, "{path}");
        assert!(report.diagnostics[0].contains("Rules.Even"), "{path}: {:?}", report.diagnostics);
        assert_eq!(accept.calls.load(Ordering::Relaxed), calls);
        // Nor can a certificate be written for it by hand.
        let module = environment.library().digest(0);
        let forged = Certificate { module, ..certificate.clone() };
        let error = environment.validate(&forged).unwrap().unwrap_err();
        assert!(matches!(error, CertError::Audit(_)), "{path}: {error}");
    }
}

#[test]
fn a_checker_must_implement_the_revision() {
    let old = environment("core-4.35.0");
    let new = environment("core-4.37.0");
    let strict = CheckOptions::default();
    let relaxed = CheckOptions { allow_other_revision: true, ..CheckOptions::default() };
    let lean = Fake::new(Verdict::Accepted);
    let nanoda = |version| Fake::of("nanoda", version, Verdict::Accepted);
    let without = Fake::of("leanchecker", "4.35.0+eb6cafb7290e", Verdict::Accepted);
    let with_gaps = ["0.4.17", "0.4.19", "0.4.31"].map(nanoda);

    // One checker of the modules' own revision is enough, in any position.
    assert_eq!(run(&old, &[&without], &strict).outcome, Outcome::Accepted);
    for backends in [[&lean as &dyn Backend, &without], [&without, &lean]] {
        let certificate = run(&new, &backends, &strict).certificate.unwrap();
        assert!(certificate.covers_own_revision(new.manifest()));
        let mut revisions = certificate.checkers.iter().map(|checker| checker.revision);
        assert!(revisions.any(|revision| revision == 1));
    }
    // Neither another revision nor one with a known gap is.
    let mut cases = vec![
        (&old, &lean, "follows lean4 revision 3, not 1"),
        (&new, &without, "follows lean4 revision 1, not 3"),
    ];
    for nanoda in &with_gaps {
        cases.push((&old, nanoda, "it accepts recursor rules that compute the wrong case"));
    }
    for (environment, backend, reason) in cases {
        let calls = backend.calls.load(Ordering::Relaxed);
        let report = run(environment, &[backend], &strict);
        assert_eq!(report.outcome, Outcome::Unsupported);
        assert!(report.diagnostics[0].contains(reason), "{:?}", report.diagnostics);
        assert_eq!(backend.calls.load(Ordering::Relaxed), calls, "it was asked");
        let certificate = run(environment, &[backend], &relaxed).certificate.unwrap();
        assert!(!certificate.covers_own_revision(environment.manifest()));
        // The certificate is as good as the check was.
        let error = environment.validate(&certificate).unwrap().unwrap_err();
        assert!(matches!(error, CertError::NotEnough { .. }), "{error}");
        assert!(error.to_string().contains(reason), "{error}");
        // Everything else is said first.
        let other = Certificate { axioms: Vec::new(), ..certificate };
        let error = environment.validate(&other).unwrap().unwrap_err();
        assert!(matches!(error, CertError::Audit(_)), "{error}");
    }
    // Next to another checker, one with a gap is useful.
    for nanoda in &with_gaps {
        let certificate = run(&old, &[nanoda, &without], &strict).certificate.unwrap();
        assert_eq!(old.validate(&certificate).unwrap(), Ok(()));
    }
    // A checker can turn out to have a gap after it signed.
    let mut certificate = run(&new, &[&Native], &strict).certificate.unwrap();
    assert_eq!(new.validate(&certificate).unwrap(), Ok(()));
    for (version, gaps) in [("0.1.0", 3), ("0.1.1", 1)] {
        certificate.checkers[0].version = version.into();
        let Err(CertError::NotEnough { revision: 3, reasons }) =
            new.validate(&certificate).unwrap()
        else {
            panic!("{version}");
        };
        let reason = format!("llvtp {version} is not enough alone, as it accepts ");
        assert!(reasons[0].starts_with(&reason), "{reasons:?}");
        assert_eq!((reasons.len(), reasons[0].matches(" and ").count()), (1, gaps - 1));
    }
    // An unknown one never counts, not even next to others.
    let unknown = nanoda("9");
    assert_eq!(run(&new, &[&lean, &unknown], &relaxed).outcome, Outcome::Unsupported);
}

/// 4.35.0 and 4.36.0 implement the same revision, so it makes no difference
/// which of them a declaration comes from.
#[test]
fn releases_of_a_revision_are_interchangeable() {
    let [first, second] = ["core-4.35.0", "core-4.36.0"].map(environment);
    assert_eq!(first.library().digest(0), second.library().digest(0));
    let backends = [&Fake::of("leanchecker", "4.35.0+eb6cafb7290e", Verdict::Accepted)];
    let report = run(&first, &[backends[0]], &CheckOptions::default());
    assert_eq!(second.validate(&report.certificate.unwrap()).unwrap(), Ok(()));

    // A library with parts from both.
    let core = source("core-4.35.0");
    let start = &core[..core.find("{\"thm\"").unwrap()];
    let mut mixed = environment_with(Manifest::lean4(), start);
    mixed.load_lean_export(source("core-4.36.0").as_bytes()).unwrap();
    let producers: Vec<String> = (modules(&mixed).iter())
        .map(|loaded| loaded.module.meta().producer_version.clone())
        .collect();
    assert_eq!(producers, ["4.35.0", "4.36.0"]);
    assert_eq!(mixed.library().digest(0), first.library().digest(0));
    for version in ["4.35.0", "4.36.0"] {
        let Some((lean, nanoda)) = real_backends(version) else { return };
        let report = run(&mixed, &[&lean, &Native, &nanoda], &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Accepted);
    }
}

#[test]
fn revocation_ends_trust_but_not_readability() {
    let environment = environment("core-4.37.0");
    let accept = Fake::new(Verdict::Accepted);
    let certificate = run(&environment, &[&accept], &CheckOptions::default()).certificate.unwrap();
    let mut container = Vec::new();
    environment.write_containers(&mut container).unwrap();
    let validate = |manifest: &Manifest| {
        let mut modules = Input::containers(&LoadOptions::default(), &container[..]);
        certificate.validate(manifest, &mut modules).unwrap()
    };
    assert_eq!(validate(environment.manifest()), Ok(()));

    let mut manifest = Manifest::lean4();
    manifest.revoked.push(Revocation {
        revision: 3,
        checker: "leanchecker".into(),
        version: "4.37.0+8ace68f13a4e".into(),
        reason: "test".into(),
    });
    assert!(matches!(validate(&manifest), Err(CertError::Revoked { .. })));
    let mut revoked = Environment::new(manifest, LoadOptions::default());
    revoked.load_containers(&container[..]).unwrap();
    let report = run(&revoked, &[&accept], &CheckOptions::default());
    assert_eq!(report.outcome, Outcome::Revoked);
    assert_eq!(accept.calls.load(Ordering::Relaxed), 1);
}

#[test]
fn certificates_are_bound_to_their_module() {
    let first = environment("core-4.37.0");
    let accept = Fake::new(Verdict::Accepted);
    let certificate = run(&first, &[&accept], &CheckOptions::default()).certificate.unwrap();
    let text = certificate.to_string();
    assert_eq!(text.parse::<Certificate>().unwrap(), certificate);

    let validate = |text: &str, environment: &Environment| {
        environment.validate(&text.parse::<Certificate>()?).unwrap()
    };
    // The same declarations in other modules are still the same.
    assert_eq!(validate(&text, &divided(&source("core-4.37.0"))), Ok(()));
    let error = validate(&text, &environment("core-4.36.0")).unwrap_err();
    assert_eq!(error, CertError::Mismatch { what: "module" });
    let error = validate(&text.replace("theory lean4 3", "theory lean4 1"), &first).unwrap_err();
    assert_eq!(error, CertError::Mismatch { what: "theory" });
    let error = validate(&text.replace("4.37.0+", "4.37.9+"), &first).unwrap_err();
    assert!(matches!(error, CertError::UnknownChecker { .. }));
    // Dropping an axiom, or calling one unused, does not go unnoticed.
    let without = |word: &str| -> String {
        text.lines().filter(|line| !line.ends_with(word)).map(|line| format!("{line}\n")).collect()
    };
    let error = validate(&without(" propext"), &first).unwrap_err();
    assert!(matches!(error, CertError::Audit(_)), "{error}");
    let error = validate(&without(" sorryAx"), &first).unwrap_err();
    assert_eq!(error, CertError::Mismatch { what: "set of axioms" });
    // One that names no checker says nothing, even if it was not read from a text.
    let empty = Certificate { checkers: Vec::new(), ..certificate.clone() };
    assert_eq!(first.validate(&empty).unwrap(), Err(CertError::NoCheckers));

    for broken in [
        "",
        "llvtp-certificate 2\n",
        &text.replace("certificate 1", "certificate 2"),
        &text[..text.len() - 1],
        &format!("{text}\n"),
        &format!("{text}note x y\n"),
        &text.replace("checker leanchecker", "checker  leanchecker"),
        &text.lines().filter(|line| !line.starts_with("checker")).collect::<Vec<_>>().join("\n"),
    ] {
        assert!(matches!(broken.parse::<Certificate>(), Err(CertError::Malformed { .. })));
    }
}

/// The toolchain of a Lean release, or `None` if it is not installed. Set
/// `LLVTP_REQUIRE_TOOLCHAINS` to make missing ones an error.
fn toolchain(version: &str) -> Option<Toolchain> {
    match Toolchain::find(version) {
        Ok(toolchain) => Some(toolchain),
        Err(error) if std::env::var_os("LLVTP_REQUIRE_TOOLCHAINS").is_none() => {
            eprintln!("SKIPPED: {error}");
            None
        }
        Err(error) => panic!("{error}"),
    }
}

fn real_backends(version: &str) -> Option<(LeanChecker, Nanoda)> {
    let toolchain = toolchain(version)?;
    Some((LeanChecker::new(toolchain.clone()).unwrap(), Nanoda::new(toolchain).unwrap()))
}

fn real_checks(version: &str) {
    let Some((lean, nanoda)) = real_backends(version) else { return };
    let source = source(&format!("core-{version}"));
    let reports = [environment_with(Manifest::lean4(), &source), divided(&source)].map(|loaded| {
        let report = run(&loaded, &[&lean, &Native, &nanoda], &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Accepted);
        assert_eq!(report.checkers.len(), 3);
        report
    });
    assert_eq!(reports[0], reports[1]);
}

#[test]
fn lean_4_35_0_accepts_its_library() {
    real_checks("4.35.0");
}

#[test]
fn lean_4_36_0_accepts_its_library() {
    real_checks("4.36.0");
}

#[test]
fn lean_4_37_0_accepts_its_library() {
    real_checks("4.37.0");
}

/// LLVTP's own checker works without Lean and follows every revision, so it is
/// enough for the modules of each release.
#[test]
fn own_checker_needs_no_toolchain() {
    let checkers =
        || llvtp_kernel::backends(["llvtp"], Choice::Given("no such toolchain")).unwrap();
    let missing =
        llvtp_kernel::backends(["llvtp", "leanchecker"], Choice::Given("no such toolchain"));
    assert!(missing.err().unwrap().to_string().contains("no such toolchain"));
    let check = |environment: &Environment| {
        let backends = |_: &_| Ok::<_, EnvError>(checkers());
        environment.check_with(backends, &CheckOptions::default()).unwrap()
    };
    let manifest = Manifest::lean4();
    for (version, revision) in [("4.35.0", 1), ("4.36.0", 1), ("4.37.0", 3)] {
        let checker = manifest.checker("llvtp", env!("CARGO_PKG_VERSION"), revision);
        assert!(checker.unwrap().gaps.is_empty());
        let source = source(&format!("core-{version}"));
        let [whole, split] =
            [environment_with(Manifest::lean4(), &source), divided(&source)].map(|environment| {
                let report = check(&environment);
                assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
                let certificate = report.certificate.unwrap();
                assert_eq!(environment.validate(&certificate).unwrap(), Ok(()));
                certificate.to_string()
            });
        // Keep both certificate bodies out of the test log on failure.
        assert!(whole == split, "splitting the Lean {version} library changed its certificate");
        let line = format!("\nchecker llvtp {} {revision}\n", env!("CARGO_PKG_VERSION"));
        assert!(
            whole.contains(&line),
            "Lean {version} certificate lacks the expected checker entry for revision {revision}"
        );
    }
    assert_eq!(check(&environment("rules-4.37.0")).outcome, Outcome::Accepted);

    let report = check(&environment_with(manifest, &wrong_proof()));
    assert_eq!(report.outcome, Outcome::Rejected);
    // The other proof is about another universe.
    let message =
        format!("llvtp {}: List.map_id: unknown universe parameter u", env!("CARGO_PKG_VERSION"));
    assert_eq!(report.diagnostics, [message]);
    for name in ["forged-nat-add", "forged-propext"] {
        assert_eq!(check(&environment(name)).outcome, Outcome::Refused);
    }
}

/// The kernel changes that docs/lean4-audit.md describes, seen from outside. If a
/// checker answers differently, what the manifest says about it is wrong.
#[test]
fn checkers_follow_their_revisions() {
    // A structure's projection under the name of another structure.
    let core = source("core-4.36.0");
    let projection = "{\"ie\":697,\"proj\":{\"idx\":0,\"struct\":5,\"typeName\":231}}";
    assert_eq!(core.matches(projection).count(), 1);
    let misnamed = core.replace(projection, &projection.replace("231", "87"));

    // What the checkers of revisions 1 and 3 accept.
    let mut cases = vec![("another structure", misnamed, [false, false])];
    for (name, expected) in [
        ("core-4.35.0", [true, true]),
        ("core-4.36.0", [true, true]),
        ("core-4.37.0", [true, true]),
        ("rules-4.37.0", [true, true]),
        ("witness-acc-intro", [true, true]),
        ("witness-acc-theorem", [true, false]),
        ("witness-partial-eta", [false, true]),
        ("witness-prop-eta", [false, true]),
    ] {
        cases.push((name, source(name), expected));
    }
    let manifest = Manifest::lean4();
    let relaxed = CheckOptions { allow_other_revision: true, ..CheckOptions::default() };
    std::thread::scope(|scope| {
        for version in ["4.35.0", "4.36.0", "4.37.0"] {
            let (cases, manifest, relaxed) = (&cases, &manifest, &relaxed);
            scope.spawn(move || {
                let Some((lean, nanoda)) = real_backends(version) else { return };
                for (name, text, [first, third]) in cases {
                    let environment = environment_with(Manifest::lean4(), text);
                    let own = modules(&environment)[0].module.meta().theory_revision;
                    for backend in [&lean as &dyn Backend, &Native, &nanoda] {
                        let (id, found) = (backend.id(), backend.version());
                        let follows = |number| manifest.checker(id, found, number);
                        // The rules of the modules, if the checker knows them.
                        let third_applies =
                            follows(3).is_some() && (own == 3 || follows(1).is_none());
                        let mut expected = if third_applies { *third } else { *first };
                        let gap = |gap: &String| gap.ends_with(name);
                        expected |= follows(1).is_some_and(|checker| checker.gaps.iter().any(gap));
                        let report = run(&environment, &[backend], relaxed);
                        let outcome = if expected { Outcome::Accepted } else { Outcome::Rejected };
                        assert_eq!(report.outcome, outcome, "{name}: {id} {found}");
                    }
                }
            });
        }
    });
}

/// Files of ABI 1.0 are read, mean the same and are written in the same way.
#[test]
fn abi_1_0_stays_readable() {
    for name in ["core-4.35.0", "core-4.36.0", "core-4.37.0"] {
        let container = record(&format!("{name}.llvtp"));
        let mut recorded = Environment::new(Manifest::lean4(), LoadOptions::default());
        recorded.load_containers(&container[..]).unwrap();
        assert!(modules(&recorded).len() > 1);
        assert_eq!(written(&recorded), container);
        let digest = recorded.library().digest(0);
        assert_eq!(format!("{digest}\n").as_bytes(), record(&format!("{name}.digest")));
        assert_eq!(environment(name).library().digest(0), digest);

        let text = String::from_utf8(record(&format!("{name}.cert"))).unwrap();
        let certificate: Certificate = text.parse().unwrap();
        assert_eq!(certificate.to_string(), text);
        assert_eq!(certificate.checkers.len(), 3);
        assert_eq!(recorded.validate(&certificate).unwrap(), Ok(()));

        let report = run(&recorded, &[&Native], &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
    }
}

/// Swaps the proofs of two theorems.
fn wrong_proof() -> String {
    let core = source("core-4.37.0");
    let value = |line: &str| line.rsplit_once("\"value\":").map(|(_, value)| value.to_owned());
    let theorems: Vec<&str> = core.lines().filter(|line| line.starts_with("{\"thm\"")).collect();
    let (first, last) = (theorems[0], theorems[theorems.len() - 1]);
    let head = last.rsplit_once("\"value\":").unwrap().0;
    core.replace(last, &format!("{head}\"value\":{}", value(first).unwrap()))
}

#[test]
fn real_checkers_reject_wrong_proofs() {
    let Some((lean, nanoda)) = real_backends("4.37.0") else { return };
    let wrong = wrong_proof();
    for environment in [environment_with(Manifest::lean4(), &wrong), divided(&wrong)] {
        for backend in [&lean as &dyn Backend, &Native, &nanoda] {
            let relaxed = CheckOptions { allow_other_revision: true, ..CheckOptions::default() };
            let report = run(&environment, &[backend], &relaxed);
            assert_eq!(report.outcome, Outcome::Rejected, "{}", backend.id());
        }
    }
}

/// This is why the audit exists. If it fails because a checker now rejects the
/// forgeries, that is good news: update the documentation.
#[test]
fn real_checkers_accept_forgeries() {
    let Some((lean, nanoda)) = real_backends("4.37.0") else { return };
    for name in ["forged-nat-add", "forged-propext"] {
        let environment = environment(name);
        let axioms = ["propext".to_owned()];
        let mut export = LeanExport::create(&Limits::default()).unwrap();
        modules(&environment).iter().for_each(|loaded| export.add(&loaded.module).unwrap());
        let count = environment.library().constant_count();
        let timeout = CheckOptions::default().timeout;
        let job = Job::new(export.finish().unwrap(), count, &axioms, timeout);
        assert_eq!(lean.check(&job, 1), Verdict::Accepted);
        assert_eq!(nanoda.check(&job, 1), Verdict::Accepted);
    }
}

#[test]
fn slow_checkers_are_stopped() {
    let Some((lean, nanoda)) = real_backends("4.37.0") else { return };
    let environment = environment("core-4.37.0");
    let timeout = std::time::Duration::from_micros(1);
    let options = CheckOptions { timeout, allow_other_revision: true, ..CheckOptions::default() };
    for (backend, reason) in [
        (&lean as &dyn Backend, "no answer within"),
        (&Native, "out of time"),
        (&nanoda, "no answer within"),
    ] {
        let report = run(&environment, &[backend], &options);
        assert_eq!(report.outcome, Outcome::Inconclusive);
        assert!(report.diagnostics[0].contains(reason), "{:?}", report.diagnostics);
    }
}

/// Reads all containers in `bytes` and returns the error.
fn load_error(environment: &mut Environment, bytes: &[u8]) -> IrError {
    match environment.load_containers(bytes).unwrap_err() {
        EnvError::Load(LoadError::Ir(error)) => error,
        error => panic!("{error}"),
    }
}

#[test]
fn failed_loading_changes_nothing() {
    let whole = divided(&source("core-4.37.0"));
    let parts: Vec<Vec<u8>> = modules(&whole).iter().map(|loaded| encode(&loaded.module)).collect();
    let [first, rest @ ..] = &parts[..] else { panic!("no modules") };
    let rest = rest.concat();

    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    let nothing = environment.write_containers(&mut Vec::new()).unwrap_err();
    assert!(matches!(nothing, EnvError::NothingLoaded), "{nothing}");
    assert!(matches!(load_error(&mut environment, &rest), IrError::MissingImport { .. }));
    assert!(environment.library().is_empty());
    let empty = environment.load_containers(&b""[..]).unwrap_err();
    assert!(matches!(empty, EnvError::Load(LoadError::Nothing)), "{empty}");

    environment.load_containers(&first[..]).unwrap();
    let mut broken = rest.clone();
    *broken.last_mut().unwrap() ^= 1;
    assert!(matches!(load_error(&mut environment, &broken), IrError::DigestMismatch { .. }));
    assert!(matches!(load_error(&mut environment, first), IrError::DuplicateConstant { .. }));
    assert_eq!(written(&environment), *first);
    environment.load_containers(&rest[..]).unwrap();
    assert_eq!(written(&environment), written(&whole));
    assert_eq!(environment.library().digest(0), whole.library().digest(0));

    // An export of the same things has nothing to add.
    environment.load_lean_export(source("core-4.37.0").as_bytes()).unwrap();
    assert_eq!(written(&environment), written(&whole));
    let accept = Fake::new(Verdict::Accepted);
    run(&environment, &[&accept], &CheckOptions::default());
    // Another release is another theory revision.
    let other = environment.load_lean_export(source("core-4.36.0").as_bytes()).unwrap_err();
    let EnvError::Load(LoadError::Import(other)) = &other else { panic!("{other}") };
    let conflict = llvtp4lean::ImportErrorKind::Ir(IrError::MixedTheories {
        expected: "lean4 3".into(),
        found: "lean4 1".into(),
    });
    assert_eq!(format!("{:?}", other.kind), format!("{conflict:?}"));

    // A module without declarations decides about the theory, too, and still does
    // after a failure.
    let first = source("core-4.37.0").lines().next().unwrap().to_owned() + "\n";
    let mut environment = environment_with(Manifest::lean4(), &first);
    assert!(environment.library().is_empty());
    let (digest, bytes) = (environment.library().digest(0), written(&environment));
    for _ in 0..3 {
        let error = environment.load_lean_export(source("core-4.36.0").as_bytes()).unwrap_err();
        assert!(error.to_string().contains("lean4 1"), "{error}");
        assert_eq!(environment.library().digest(0), digest);
        assert_eq!(written(&environment), bytes);
    }
    environment.load_lean_export(source("core-4.37.0").as_bytes()).unwrap();
    run(&environment, &[&accept], &CheckOptions::default());

    // Without any module, everything can still be loaded after a failure.
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    let broken = [&parts[0][..], &broken].concat();
    assert!(matches!(load_error(&mut environment, &broken), IrError::DigestMismatch { .. }));
    environment.load_lean_export(source("core-4.36.0").as_bytes()).unwrap();
}

/// What was imported has to be readable again under the same limits.
#[test]
fn imports_respect_the_size_of_containers() {
    let text = source("core-4.37.0");
    for module_terms in [100, usize::MAX] {
        let options = LoadOptions { module_terms, ..LoadOptions::default() };
        let mut whole = Environment::new(Manifest::lean4(), options);
        whole.load_lean_export(text.as_bytes()).unwrap();
        let sizes: Vec<u64> =
            modules(&whole).iter().map(|loaded| encode(&loaded.module).len() as u64).collect();
        assert_eq!(sizes.len() > 1, module_terms == 100);
        let largest = *sizes.iter().max().unwrap();
        let load = |container_bytes: u64| {
            let limits = Limits { container_bytes, ..Limits::default() };
            let options = LoadOptions { module_terms, limits };
            let mut environment = Environment::new(Manifest::lean4(), options);
            let result = environment.load_lean_export(text.as_bytes());
            (environment, result)
        };
        // The limit is for each, not for all together.
        let (environment, result) = load(largest);
        result.unwrap();
        assert_eq!(written(&environment), written(&whole));
        run(&environment, &[&Fake::new(Verdict::Accepted)], &CheckOptions::default());
        let (environment, result) = load(largest - 1);
        let error = result.unwrap_err();
        assert!(matches!(&error, EnvError::Load(LoadError::Ir(IrError::Limit { .. }))), "{error}");
        assert!(environment.library().is_empty());
    }
}

#[test]
fn split_exports_respect_the_list_limit_on_imported_constants() {
    // Lean 4.37.0 exports the same Nat block as the core fixture, then these
    // three records for `def testNat : Nat := Nat.succ Nat.zero`.
    let core = source("core-4.37.0");
    let (nat, _) = core.split_once(r#"{"in":12,"#).unwrap();
    let text = nat.to_owned()
        + r#"{"in":12,"str":{"pre":0,"str":"testNat"}}
{"app":{"arg":6,"fn":11},"ie":36}
{"def":{"all":[12],"hints":{"regular":1},"levelParams":[],"name":12,"safety":"safe","type":1,"value":36}}
"#;
    let environment = |list_len| {
        let limits = Limits { list_len, ..Limits::default() };
        Environment::new(Manifest::lean4(), LoadOptions { module_terms: 1, limits })
    };
    // A failure in the second module must also take back the first.
    let mut small = environment(2);
    let prior = core.lines().next().unwrap().to_owned()
        + r#"
{"in":1,"str":{"pre":0,"str":"Before"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
"#;
    small.load_lean_export(prior.as_bytes()).unwrap();
    let before = (small.library().digest(0), written(&small));
    let error = small.load_lean_export(text.as_bytes()).unwrap_err();
    let EnvError::Load(LoadError::Import(error)) = error else { panic!("{error}") };
    assert!(
        matches!(
            error.kind,
            llvtp4lean::ImportErrorKind::Ir(IrError::Limit { what: "list length", limit: 2 })
        ),
        "{error}"
    );
    assert_eq!((small.library().digest(0), written(&small)), before);
    small.load_lean_export(nat.as_bytes()).unwrap();

    let mut exact = environment(3);
    exact.load_lean_export(text.as_bytes()).unwrap();
    let parts = modules(&exact);
    assert_eq!(parts.len(), 2);
    assert_eq!(parts[1].module.imports()[0].constants.len(), 3);
    let mut reloaded = environment(3);
    reloaded.load_containers(&written(&exact)[..]).unwrap();
    assert_eq!(written(&exact), written(&reloaded));
    for env in [&exact, &reloaded] {
        assert_eq!(run(env, &[&Native], &CheckOptions::default()).outcome, Outcome::Accepted);
    }
}

/// A module says what its imports have to be. Put on top of something else, it
/// does not link, so an audited base cannot be exchanged for a forged one.
#[test]
fn modules_cannot_be_moved_to_another_base() {
    let genuine = modules(&divided(&source("core-4.37.0")));
    let forged = modules(&divided(&source("forged-nat-add")));
    let declares_nat_add = |loaded: &Loaded| loaded.module.name_index().find("Nat.add").is_some();
    let at = genuine.iter().position(declares_nat_add).unwrap();
    let forged_at = forged.iter().position(declares_nat_add).unwrap();
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    for loaded in &forged[..=forged_at] {
        environment.load_containers(&encode(&loaded.module)[..]).unwrap();
    }
    let user = (genuine[at + 1..].iter())
        .find(|loaded| {
            let id = genuine[at].module.name_index().find("Nat.add").unwrap();
            let name = genuine[at].digests.name(genuine[at].module.decl(id).name());
            loaded.module.imports().iter().any(|import| import.key.name == *name)
        })
        .expect("something uses `Nat.add`");
    let error = load_error(&mut environment, &encode(&user.module));
    assert!(
        matches!(error, IrError::ImportMismatch { .. } | IrError::MissingImport { .. }),
        "{error}"
    );
}

#[test]
fn files_are_read_as_one_library() {
    let dir = llvtp4lean::TempDir::new().unwrap();
    let path = |name: &str| dir.path().join(name);
    let whole = divided(&source("core-4.37.0"));
    let parts: Vec<Vec<u8>> = modules(&whole).iter().map(|loaded| encode(&loaded.module)).collect();
    std::fs::write(path("a"), parts[..2].concat()).unwrap();
    std::fs::write(path("b"), parts[2..].concat()).unwrap();
    std::fs::write(path("c"), source("core-4.37.0")).unwrap();
    std::fs::write(path("empty"), "").unwrap();
    let manifest = Manifest::lean4();
    let read = |names: &[&str], options: LoadOptions| {
        let mut files = Files::new(&manifest, options, names.iter().map(|name| path(name)));
        let mut library = Library::new();
        while files.next_module(&mut library)?.is_some() {}
        Ok::<_, LoadError>(library.digest(0))
    };
    let expected = whole.library().digest(0);
    for names in [&["a", "b"][..], &["c"], &["a", "c"], &["a", "b", "c"]] {
        assert_eq!(read(names, LoadOptions::default()).unwrap(), expected, "{names:?}");
    }
    for (names, culprit) in
        [(&["b", "a"][..], "b"), (&["a", "a"], "a"), (&["a", "empty"], "empty"), (&["d"], "d")]
    {
        let error = read(names, LoadOptions::default()).unwrap_err();
        let message = error.to_string();
        assert!(message.starts_with(path(culprit).to_str().unwrap()), "{message}");
    }

    // The limit holds for what is kept about earlier modules, too.
    let limited = |memory: u64| {
        let limits = Limits { memory, ..Limits::default() };
        LoadOptions { limits, ..LoadOptions::default() }
    };
    let largest = modules(&whole).iter().map(|loaded| loaded.module.memory()).max().unwrap();
    read(&["a", "b"], limited(largest + 40_000)).unwrap();
    let error = read(&["a", "b"], limited(largest + 1000)).unwrap_err();
    let limit = IrError::Limit { what: "memory", limit: largest + 1000 };
    assert!(matches!(error.cause(), LoadError::Ir(error) if *error == limit), "{error}");
}

#[test]
fn checks_respect_the_memory_limit() {
    let source = source("core-4.37.0");
    let check = |memory: u64| {
        let mut options = LoadOptions { module_terms: 100, ..LoadOptions::default() };
        options.limits.memory = memory;
        let manifest = Manifest::lean4();
        let mut modules = Input::lean_export(&manifest, &options, source.as_bytes());
        let accept = Fake::new(Verdict::Accepted);
        let backends = |_: &_| Ok::<_, LoadError>(vec![Box::new(accept) as Box<dyn Backend>]);
        let limits = &options.limits;
        llvtp_kernel::check(&manifest, limits, &mut modules, backends, &CheckOptions::default())
            .map(|report| report.outcome)
    };
    assert_eq!(check(2_000_000).unwrap(), Outcome::Accepted);
    assert!(check(200_000).unwrap_err().to_string().contains("memory > 200000"));
}

#[test]
fn output_files_appear_only_when_complete() {
    use std::io::Write;
    let dir = llvtp4lean::TempDir::new().unwrap();
    let path = dir.path().join("out");
    let names = || std::fs::read_dir(dir.path()).unwrap().count();
    let mut output = Output::create(&path).unwrap();
    output.write_all(b"incomplete").unwrap();
    output.flush().unwrap();
    assert!(!path.exists() && names() == 1);
    drop(output);
    assert_eq!(names(), 0);

    Output::save(&path, b"first").unwrap();
    let mut output = Output::create(&path).unwrap();
    output.write_all(b"incomplete").unwrap();
    drop(output);
    assert_eq!(std::fs::read(&path).unwrap(), b"first");
    Output::save(&path, b"second").unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), b"second");
    assert_eq!(names(), 1);
    #[cfg(unix)]
    {
        let link = dir.path().join("link");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        Output::save(&link, b"third").unwrap();
        assert!(link.is_symlink());
        assert_eq!(std::fs::read(&path).unwrap(), b"third");
        Output::save("/dev/null", b"nothing").unwrap();
    }
    assert!(Output::create(dir.path().join("missing/out")).is_err());
}

fn lean_meta(version: &str) -> Meta {
    let manifest = Manifest::lean4();
    let release = manifest.releases.iter().find(|release| release.version == version).unwrap();
    Meta {
        theory: manifest.theory.clone(),
        theory_revision: release.revision,
        producer_name: "lean".into(),
        producer_version: release.version.clone(),
        producer_commit: release.commit.clone(),
        ..Meta::default()
    }
}

/// Long enough for slow computers, and far too short for what these tests are about:
/// work that grows with the product of two sizes.
const SHORT: std::time::Duration = std::time::Duration::from_secs(15);

fn audit_soon(module: &Module, axioms: Option<Vec<PermittedAxiom>>) -> Report {
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    environment.load_containers(&encode(module)[..]).unwrap();
    let start = std::time::Instant::now();
    let options = options(AuditOptions { axioms, required: Vec::new() });
    let report = run(&environment, &[&Fake::new(Verdict::Accepted)], &options);
    assert!(start.elapsed() < SHORT, "{:?}", start.elapsed());
    report
}

fn constructors_with_a_common_type() -> Module {
    const COUNT: u32 = 5000;
    const FIELDS: u32 = 100_000;
    let mut b = ModuleBuilder::new(Limits::default());
    let mut name = |prefix: NameId, part: &str| {
        let part = b.string(part).unwrap();
        b.name(Name::Str(prefix, part)).unwrap()
    };
    let own = name(NameId::ANONYMOUS, "Large");
    let recursor = name(own, "rec");
    let ctors: Vec<NameId> = (0..COUNT).map(|at| name(own, &format!("c{at}"))).collect();
    let prop = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let levels = b.levels(&[]).unwrap();
    let mut ty = b.expr(Expr::Const(own, levels)).unwrap();
    for _ in 0..FIELDS {
        let (name, info) = (NameId::ANONYMOUS, BinderInfo::Default);
        ty = b.expr(Expr::Pi { name, info, ty: prop, body: ty }).unwrap();
    }
    let head = |name, ty| Head { name, level_params: Box::new([]), ty };
    let block = |num_fields: u32| InductiveBlock {
        types: Box::new([InductiveType {
            head: head(own, prop),
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            is_unsafe: false,
            all: Box::new([own]),
            ctors: ctors.clone().into(),
        }]),
        ctors: (0..COUNT)
            .zip(&ctors)
            .map(|(index, &name)| Constructor {
                head: head(name, ty),
                inductive: own,
                index,
                num_params: 0,
                num_fields,
                is_unsafe: false,
            })
            .collect(),
        recursors: Box::new([Recursor {
            head: head(recursor, prop),
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: COUNT,
            rules: Box::new([]),
            k: false,
            is_unsafe: false,
            all: Box::new([own]),
        }]),
    };
    b.add_decl(Decl::Inductive(Box::new(block(FIELDS)))).unwrap();
    b.finish(lean_meta("4.37.0"))
}

/// The time limit starts with the checkers, so the audit must not take long.
#[test]
fn constructors_with_a_common_type_are_audited_soon() {
    let report = audit_soon(&constructors_with_a_common_type(), None);
    assert_eq!(report.outcome, Outcome::Accepted);
}

#[test]
fn constructors_with_a_common_type_respect_the_native_timeout() {
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    environment.load_containers(&encode(&constructors_with_a_common_type())[..]).unwrap();
    let timeout = std::time::Duration::from_millis(20);
    let options = CheckOptions { timeout, ..CheckOptions::default() };
    let start = std::time::Instant::now();
    let report = run(&environment, &[&Native], &options);
    assert!(start.elapsed() < SHORT, "{:?}", start.elapsed());
    assert_eq!(report.outcome, Outcome::Inconclusive);
    assert!(report.diagnostics[0].contains("out of time"), "{:?}", report.diagnostics);
}

/// A certificate can permit any number of axioms, and so can the options.
#[test]
fn many_axioms_are_audited_soon() {
    const COUNT: usize = 30_000;
    let mut b = ModuleBuilder::new(Limits::default());
    let ty = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let levels = b.levels(&[]).unwrap();
    let mut all = ty;
    for at in 0..COUNT {
        let part = b.string(&format!("a{at}")).unwrap();
        let name = b.name(Name::Str(NameId::ANONYMOUS, part)).unwrap();
        let head = Head { name, level_params: Box::new([]), ty };
        b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
        let axiom = b.expr(Expr::Const(name, levels)).unwrap();
        all = b.expr(Expr::App(all, axiom)).unwrap();
    }
    // The first theorem mentions all axioms, and the others mention only that one.
    for at in 0..COUNT {
        let part = b.string(&format!("b{at}")).unwrap();
        let name = b.name(Name::Str(NameId::ANONYMOUS, part)).unwrap();
        let head = Head { name, level_params: Box::new([]), ty: all };
        b.add_decl(Decl::Theorem { head, value: ty, all: Box::new([]) }).unwrap();
        if at == 0 {
            all = b.expr(Expr::Const(name, levels)).unwrap();
        }
    }
    let module = b.finish(lean_meta("4.37.0"));
    let permitted = |count: usize| {
        let entry = |at| PermittedAxiom { name: format!("a{at}"), digest: None };
        Some((0..count).map(entry).collect())
    };
    let report = audit_soon(&module, permitted(200_000));
    assert_eq!(report.outcome, Outcome::Accepted);
    let axioms = report.audit.unwrap().axioms;
    assert_eq!(axioms.len(), COUNT);
    assert!(axioms.iter().all(|axiom| axiom.permitted && axiom.dependents == COUNT));

    // The first declaration that uses an axiom is named, once for each axiom.
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    environment.load_containers(&encode(&module)[..]).unwrap();
    let options = options(AuditOptions { axioms: permitted(COUNT - 2), required: Vec::new() });
    let report = environment.check(&[&Fake::new(Verdict::Accepted)], &options).unwrap();
    let expected = [COUNT - 2, COUNT - 1]
        .map(|at| format!("`b0` depends on `a{at}`, which is not a permitted axiom"));
    assert_eq!((report.outcome, report.diagnostics), (Outcome::Refused, expected.to_vec()));
}

/// A type `C` with so many parameters, and in another module a type `T` that is nested in `C`
/// as often as `uses` says. Each time the last parameter is another function with the result
/// `T`, and the others are the same. The recursors have only what the audit looks at.
fn nested_with_parameters(params: u32, uses: u32, is_reflexive: bool) -> Vec<u8> {
    let anonymous = NameId::ANONYMOUS;
    let pi = |b: &mut ModuleBuilder, ty, body| {
        b.expr(Expr::Pi { name: anonymous, info: BinderInfo::Default, ty, body }).unwrap()
    };
    let name = |b: &mut ModuleBuilder, prefix, part: &str| {
        let part = b.string(part).unwrap();
        b.name(Name::Str(prefix, part)).unwrap()
    };
    let constant = |b: &mut ModuleBuilder, name| {
        let levels = b.levels(&[]).unwrap();
        b.expr(Expr::Const(name, levels)).unwrap()
    };
    let head = |name, ty| Head { name, level_params: Box::new([]), ty };
    struct Block {
        name: NameId,
        ctor: NameId,
        ctor_type: ExprId,
        params: u32,
        fields: u32,
        /// Type and arguments of the constructors of other types.
        recursor: (ExprId, u32),
        is_rec: bool,
        is_reflexive: bool,
    }
    let block = |b: &mut ModuleBuilder, given: Block| {
        let sort = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
        let all: Box<[NameId]> = Box::new([given.name]);
        let recursors = (0..=given.recursor.1)
            .map(|at| {
                let part = if at == 0 { "rec".to_owned() } else { format!("rec_{at}") };
                Recursor {
                    head: head(name(b, given.name, &part), given.recursor.0),
                    num_params: given.params,
                    num_indices: 0,
                    num_motives: 0,
                    num_minors: given.recursor.1 + 1,
                    rules: Box::new([]),
                    k: false,
                    is_unsafe: false,
                    all: all.clone(),
                }
            })
            .collect();
        let block = InductiveBlock {
            types: Box::new([InductiveType {
                head: head(given.name, sort),
                num_params: given.params,
                num_indices: 0,
                num_nested: given.recursor.1,
                is_rec: given.is_rec,
                is_reflexive: given.is_reflexive,
                is_unsafe: false,
                all: all.clone(),
                ctors: Box::new([given.ctor]),
            }]),
            ctors: Box::new([Constructor {
                head: head(given.ctor, given.ctor_type),
                inductive: given.name,
                index: 0,
                num_params: given.params,
                num_fields: given.fields,
                is_unsafe: false,
            }]),
            recursors,
        };
        b.add_decl(Decl::Inductive(Box::new(block))).unwrap();
    };

    let mut b = ModuleBuilder::new(Limits::default());
    let own = name(&mut b, anonymous, "C");
    let ctor = name(&mut b, own, "mk");
    let sort = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let result = constant(&mut b, own);
    // The argument has the last parameter as its type, but with something around it that
    // the recursor lacks, like `outParam`. So it is not written as a function, and it takes
    // all uses to find that out.
    let last = b.expr(Expr::BVar(0)).unwrap();
    let last = b.expr(Expr::App(sort, last)).unwrap();
    let mut ctor_type = pi(&mut b, last, result);
    for _ in 0..params {
        ctor_type = pi(&mut b, sort, ctor_type);
    }
    block(
        &mut b,
        Block {
            name: own,
            ctor,
            ctor_type,
            params,
            fields: 1,
            recursor: (sort, 0),
            is_rec: false,
            is_reflexive: false,
        },
    );
    let base = b.finish(lean_meta("4.37.0"));
    let mut library = Library::new();
    let digests = ModuleDigests::compute(&base, &Limits::default()).unwrap();
    let id = library.link(&base, &digests, &Limits::default()).unwrap();

    let mut b = ModuleBuilder::new(Limits::default());
    let container = name(&mut b, anonymous, "C");
    b.import(container, library.key(id)).unwrap();
    let make = name(&mut b, container, "mk");
    b.import(make, library.key(id)).unwrap();
    let own = name(&mut b, anonymous, "T");
    let ctor = name(&mut b, own, "mk");
    let sort = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let (this, container, make) =
        (constant(&mut b, own), constant(&mut b, container), constant(&mut b, make));
    let apply = |b: &mut ModuleBuilder, mut function, count: u32| {
        for _ in 0..count {
            function = b.expr(Expr::App(function, sort)).unwrap();
        }
        function
    };
    // All but the last parameter are shared.
    let (container, make) = (apply(&mut b, container, params - 1), apply(&mut b, make, params - 1));
    let (mut ctor_type, mut recursor) = (this, sort);
    let mut function = this;
    for _ in 0..uses {
        function = pi(&mut b, sort, function);
        let used = b.expr(Expr::App(container, function)).unwrap();
        ctor_type = pi(&mut b, used, ctor_type);
        let argument = b.expr(Expr::BVar(0)).unwrap();
        let made = b.expr(Expr::App(make, function)).unwrap();
        let made = b.expr(Expr::App(made, argument)).unwrap();
        // Whatever comes in place of the motive, this is applied to it.
        let made = b.expr(Expr::App(sort, made)).unwrap();
        let minor = pi(&mut b, function, made);
        recursor = pi(&mut b, minor, recursor);
    }
    recursor = pi(&mut b, sort, recursor);
    block(
        &mut b,
        Block {
            name: own,
            ctor,
            ctor_type,
            params: 0,
            fields: uses,
            recursor: (recursor, uses),
            is_rec: true,
            is_reflexive,
        },
    );
    [encode(&base), encode(&b.finish(lean_meta("4.37.0")))].concat()
}

/// A type with many parameters can be used many times, and then the audit looks at the
/// same parameters each time. There is a limit for it.
#[test]
fn nesting_in_types_with_many_parameters_is_audited_soon() {
    let outcome = |params, uses, is_reflexive| {
        let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
        let modules = nested_with_parameters(params, uses, is_reflexive);
        environment.load_containers(&modules[..]).unwrap();
        let start = std::time::Instant::now();
        let accept = Fake::new(Verdict::Accepted);
        let outcome = run(&environment, &[&accept], &CheckOptions::default()).outcome;
        assert!(start.elapsed() < SHORT, "{:?}", start.elapsed());
        outcome
    };
    for (params, uses) in [(1, 1), (200, 20), (2000, 1000)] {
        assert_eq!(outcome(params, uses, false), Outcome::Accepted, "{params} {uses}");
        assert_eq!(outcome(params, uses, true), Outcome::Refused, "{params} {uses}");
    }
}

/// What the audit remembers about the types of one module counts when the next is read.
#[test]
fn audits_respect_the_memory_limit() {
    const FIELDS: u32 = 50_000;
    let module = |at: u32, num_params: u32| {
        let mut b = ModuleBuilder::new(Limits::default());
        let mut name = |prefix: NameId, part: &str| {
            let part = b.string(part).unwrap();
            b.name(Name::Str(prefix, part)).unwrap()
        };
        let own = name(NameId::ANONYMOUS, &format!("T{at}"));
        let (ctor, recursor) = (name(own, "mk"), name(own, "rec"));
        let sort = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
        let levels = b.levels(&[]).unwrap();
        let mut ty = b.expr(Expr::Const(own, levels)).unwrap();
        for _ in 0..FIELDS {
            let (name, info) = (NameId::ANONYMOUS, BinderInfo::Default);
            ty = b.expr(Expr::Pi { name, info, ty: sort, body: ty }).unwrap();
        }
        let head = |name, ty| Head { name, level_params: Box::new([]), ty };
        let all: Box<[NameId]> = Box::new([own]);
        let block = InductiveBlock {
            types: Box::new([InductiveType {
                head: head(own, sort),
                num_params,
                num_indices: 0,
                num_nested: 0,
                is_rec: false,
                is_reflexive: false,
                is_unsafe: false,
                all: all.clone(),
                ctors: Box::new([ctor]),
            }]),
            ctors: Box::new([Constructor {
                head: head(ctor, ty),
                inductive: own,
                index: 0,
                num_params,
                num_fields: FIELDS - num_params,
                is_unsafe: false,
            }]),
            recursors: Box::new([Recursor {
                head: head(recursor, sort),
                num_params,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
                all,
            }]),
        };
        b.add_decl(Decl::Inductive(Box::new(block))).unwrap();
        b.finish(lean_meta("4.37.0"))
    };
    let manifest = Manifest::lean4();
    let mut options = LoadOptions::default();
    options.limits.memory = 2 * module(0, 1).memory();
    // Only constructors of types with parameters are remembered.
    for (num_params, fits) in [(0, true), (1, false)] {
        let bytes: Vec<u8> = (0..20).flat_map(|at| encode(&module(at, num_params))).collect();
        let accept = Fake::new(Verdict::Accepted);
        let backends = |_: &_| Ok::<_, LoadError>(vec![Box::new(accept) as Box<dyn Backend>]);
        let mut modules = Input::containers(&options, &bytes[..]);
        let checks = CheckOptions::default();
        let result =
            llvtp_kernel::check(&manifest, &options.limits, &mut modules, backends, &checks);
        match result {
            Ok(report) => assert!(fits && report.outcome == Outcome::Accepted, "{report:?}"),
            Err(error) => assert!(!fits && error.to_string().contains("memory >"), "{error}"),
        }
    }
}

/// `llvtp.h` promises that the environment is as before.
#[test]
fn a_failed_import_does_not_use_up_the_memory() {
    // Small modules, so that the memory is nearly full when one does not fit any more.
    let mut large = Vec::new();
    for part in 0..1000 {
        let mut b = ModuleBuilder::new(Limits::default());
        let ty = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
        for at in 0..100 {
            let text = b.string(&format!("a{part}_{at}")).unwrap();
            let name = b.name(Name::Str(NameId::ANONYMOUS, text)).unwrap();
            let head = Head { name, level_params: Box::new([]), ty };
            b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
        }
        large.extend(encode(&b.finish(lean_meta("4.37.0"))));
    }
    let limits = Limits { memory: 16 << 20, ..Limits::default() };
    let options = LoadOptions { limits, ..LoadOptions::default() };
    let mut environment = Environment::new(Manifest::lean4(), options);
    let core = source("core-4.37.0");
    for _ in 0..2 {
        let before = environment.library().memory();
        let error = environment.load_containers(&large[..]).unwrap_err();
        assert_eq!(environment.library().memory(), before);
        let expected = IrError::Limit { what: "memory", limit: 16 << 20 };
        assert!(
            matches!(&error, EnvError::Load(LoadError::Ir(found)) if *found == expected),
            "{error}"
        );
        environment.load_lean_export(core.as_bytes()).unwrap();
        run(&environment, &[&Fake::new(Verdict::Accepted)], &CheckOptions::default());
    }
}

/// What was imported can be read with the same memory. Checkers need more.
#[test]
fn imports_respect_the_memory_for_reading() {
    let text = source("rules-4.37.0");
    let mut found = Vec::new();
    for kilobytes in (3000..9000).step_by(50) {
        let limits = Limits { memory: kilobytes << 10, ..Limits::default() };
        let options = LoadOptions { limits, ..LoadOptions::default() };
        let mut environment = Environment::new(Manifest::lean4(), options);
        let imported = environment.load_lean_export(text.as_bytes()).is_ok();
        if imported {
            environment.check(&[], &CheckOptions::default()).unwrap();
        }
        found.push(imported);
    }
    assert!(found.starts_with(&[false]) && found.ends_with(&[true]), "{found:?}");
}
