use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use llvtp_ir::Limits;
use llvtp_kernel::{
    Backend, Capabilities, CertError, Certificate, CheckOptions, Environment, Job, LeanChecker,
    Nanoda, Outcome, Report, Toolchain, Verdict,
};
use llvtp_theory::{AuditOptions, Manifest, PermittedAxiom, Revocation};

fn source(name: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    std::fs::read_to_string(dir.join(format!("{name}.ndjson"))).unwrap()
}

fn environment_with(manifest: Manifest, text: &str) -> Environment {
    let mut environment = Environment::new(manifest, Limits::default());
    environment.load_lean_export(text.as_bytes()).unwrap();
    environment
}

fn environment(name: &str) -> Environment {
    environment_with(Manifest::lean4(), &source(name))
}

/// A checker with a fixed answer.
struct Fake {
    version: &'static str,
    verdict: Verdict,
    calls: AtomicUsize,
}

impl Fake {
    /// Passes for the version of nanoda that belongs to revision 3.
    fn new(verdict: Verdict) -> Self {
        Self { version: "0.4.31", verdict, calls: AtomicUsize::new(0) }
    }
}

impl Backend for Fake {
    fn id(&self) -> &str {
        "nanoda"
    }
    fn version(&self) -> &str {
        self.version
    }
    fn capabilities(&self) -> Capabilities {
        Capabilities::default()
    }
    fn check(&self, _: &Job<'_>) -> Verdict {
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
fn verdicts_are_combined_cautiously() {
    let environment = environment("core-4.37.1");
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
        let report = run(&environment(name), &[&accept], &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Refused);
        assert!(report.diagnostics[0].contains(constant), "{:?}", report.diagnostics);
        assert_eq!(accept.calls.load(Ordering::Relaxed), 0);
    }
}

#[test]
fn axioms_are_judged_by_use_and_statement() {
    let environment = environment("core-4.37.1");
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
    let mut wrong = both;
    wrong[0].digest = Some(environment.loaded().unwrap().digests.module());
    assert_eq!(check(Some(wrong), &[]).outcome, Outcome::Refused);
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
    let core = source("core-4.37.1");
    let meta = format!("{}\n", core.lines().next().unwrap());
    refused(Manifest::lean4(), &meta, "declares nothing");
    let marked = core.replacen("\"safety\":\"safe\"", "\"safety\":\"unsafe\"", 1);
    refused(Manifest::lean4(), &marked, "unsafe or partial");
    let mut narrow = Manifest::lean4();
    narrow.terms.retain(|term| term != "let");
    refused(narrow, &core, "no `let` terms");
    let mut narrow = Manifest::lean4();
    narrow.declarations.retain(|decl| decl != "opaque");
    refused(narrow, &core, "`Lean.opaqueId`");
}

#[test]
fn checkers_must_implement_the_revision() {
    let environment = environment("core-4.35.0");
    let newer = Fake::new(Verdict::Accepted);
    let report = run(&environment, &[&newer], &CheckOptions::default());
    assert_eq!(report.outcome, Outcome::Unsupported);

    let relaxed = CheckOptions { allow_other_revision: true, ..CheckOptions::default() };
    let certificate = run(&environment, &[&newer], &relaxed).certificate.unwrap();
    assert_eq!((certificate.revision, certificate.checkers[0].revision), (1, 3));

    let unknown = Fake { version: "9", ..Fake::new(Verdict::Accepted) };
    assert_eq!(run(&environment, &[&unknown], &relaxed).outcome, Outcome::Unsupported);
}

#[test]
fn revocation_ends_trust_but_not_readability() {
    let environment = environment("core-4.37.1");
    let accept = Fake::new(Verdict::Accepted);
    let certificate = run(&environment, &[&accept], &CheckOptions::default()).certificate.unwrap();
    let loaded = environment.loaded().unwrap();
    let validate =
        |manifest: &Manifest| certificate.validate(manifest, &loaded.module, &loaded.digests);
    assert_eq!(validate(environment.manifest()), Ok(()));

    let mut manifest = Manifest::lean4();
    manifest.revoked.push(Revocation {
        revision: 3,
        checker: "nanoda".into(),
        version: "0.4.31".into(),
        reason: "test".into(),
    });
    assert!(matches!(validate(&manifest), Err(CertError::Revoked { .. })));
    let mut revoked = Environment::new(manifest, Limits::default());
    revoked.load_container(&llvtp_ir::encode(&loaded.module)).unwrap();
    let report = run(&revoked, &[&accept], &CheckOptions::default());
    assert_eq!(report.outcome, Outcome::Revoked);
    assert_eq!(accept.calls.load(Ordering::Relaxed), 1);
}

#[test]
fn certificates_are_bound_to_their_module() {
    let first = environment("core-4.37.1");
    let accept = Fake::new(Verdict::Accepted);
    let certificate = run(&first, &[&accept], &CheckOptions::default()).certificate.unwrap();
    let text = certificate.to_string();
    assert_eq!(text.parse::<Certificate>().unwrap(), certificate);

    let validate = |text: &str, environment: &Environment| {
        let loaded = environment.loaded().unwrap();
        let certificate = text.parse::<Certificate>()?;
        certificate.validate(environment.manifest(), &loaded.module, &loaded.digests)
    };
    let error = validate(&text, &environment("core-4.36.0")).unwrap_err();
    assert_eq!(error, CertError::Mismatch { what: "module" });
    let error = validate(&text.replace("theory lean4 3", "theory lean4 2"), &first).unwrap_err();
    assert_eq!(error, CertError::Mismatch { what: "theory" });
    let error = validate(&text.replace("0.4.31", "0.4.99"), &first).unwrap_err();
    assert!(matches!(error, CertError::UnknownChecker { .. }));
    // Dropping an axiom, or calling one unused, does not go unnoticed.
    let without = |word: &str| -> String {
        text.lines().filter(|line| !line.ends_with(word)).map(|line| format!("{line}\n")).collect()
    };
    let error = validate(&without(" propext"), &first).unwrap_err();
    assert!(matches!(error, CertError::Audit(_)), "{error}");
    let error = validate(&without(" sorryAx"), &first).unwrap_err();
    assert_eq!(error, CertError::Mismatch { what: "set of axioms" });

    for broken in [
        "",
        "llvtp-certificate 2\n",
        &text.replace("certificate 1", "certificate 2"),
        &text[..text.len() - 1],
        &format!("{text}\n"),
        &format!("{text}note x y\n"),
        &text.replace("checker nanoda", "checker  nanoda"),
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
    let report =
        run(&environment(&format!("core-{version}")), &[&lean, &nanoda], &CheckOptions::default());
    assert_eq!(report.outcome, Outcome::Accepted);
    assert_eq!(report.checkers.len(), 2);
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
fn lean_4_37_1_accepts_its_library() {
    real_checks("4.37.1");
}

/// Swaps the proofs of two theorems.
fn wrong_proof() -> String {
    let core = source("core-4.37.1");
    let value = |line: &str| line.rsplit_once("\"value\":").map(|(_, value)| value.to_owned());
    let theorems: Vec<&str> = core.lines().filter(|line| line.starts_with("{\"thm\"")).collect();
    let (first, last) = (theorems[0], theorems[theorems.len() - 1]);
    let head = last.rsplit_once("\"value\":").unwrap().0;
    core.replace(last, &format!("{head}\"value\":{}", value(first).unwrap()))
}

#[test]
fn real_checkers_reject_wrong_proofs() {
    let Some((lean, nanoda)) = real_backends("4.37.1") else { return };
    let environment = environment_with(Manifest::lean4(), &wrong_proof());
    for backend in [&lean as &dyn Backend, &nanoda] {
        let report = run(&environment, &[backend], &CheckOptions::default());
        assert_eq!(report.outcome, Outcome::Rejected, "{}", backend.id());
    }
}

/// This is why the audit exists. If it fails because a checker now rejects the
/// forgeries, that is good news: update the documentation.
#[test]
fn real_checkers_accept_forgeries() {
    let Some((lean, nanoda)) = real_backends("4.37.1") else { return };
    for name in ["forged-nat-add", "forged-propext"] {
        let environment = environment(name);
        let axioms = ["propext".to_owned()];
        let module = &environment.loaded().unwrap().module;
        let job = Job::new(module, &axioms, CheckOptions::default().timeout);
        assert_eq!(lean.check(&job), Verdict::Accepted);
        assert_eq!(nanoda.check(&job), Verdict::Accepted);
    }
}

#[test]
fn slow_checkers_are_stopped() {
    let Some((lean, nanoda)) = real_backends("4.37.1") else { return };
    let environment = environment("core-4.37.1");
    let options =
        CheckOptions { timeout: std::time::Duration::from_micros(1), ..CheckOptions::default() };
    for backend in [&lean as &dyn Backend, &nanoda] {
        let report = run(&environment, &[backend], &options);
        assert_eq!(report.outcome, Outcome::Inconclusive);
        assert!(report.diagnostics[0].contains("no answer within"), "{:?}", report.diagnostics);
    }
}
