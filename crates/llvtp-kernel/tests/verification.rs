//! The proofs about LLVTP's own checker in `verification/`: that they are
//! correct, and that the recorded test vectors are what their models compute.
//! See docs/verification.md.

use std::path::Path;
use std::process::Command;

use llvtp_kernel::{CheckOptions, Choice, EnvError, Environment, LoadOptions, Outcome, Toolchain};
use llvtp_theory::{AuditOptions, Manifest};
use llvtp4lean::TempDir;

#[test]
fn proofs_about_the_checker_are_correct() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let read = |path: &Path| {
        std::fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
    };
    let version = read(&root.join("verification/lean-toolchain"));
    let version = version.trim().strip_prefix("leanprover/lean4:v").unwrap();
    if let Err(error) = Toolchain::find(version) {
        assert!(std::env::var_os("LLVTP_REQUIRE_TOOLCHAINS").is_none(), "{error}");
        eprintln!("SKIPPED: {error}");
        return;
    }
    let output = TempDir::new().unwrap();
    let script = Command::new(root.join("scripts/verify.sh")).arg(output.path()).output().unwrap();
    let messages = [script.stdout, script.stderr].map(|text| String::from_utf8(text).unwrap());
    assert!(script.status.success(), "{}{}", messages[0], messages[1]);

    for name in ["levels.txt", "terms.txt", "numbers.txt"] {
        let made = read(&output.path().join("verified").join(name));
        let recorded = read(&root.join("tests/fixtures/verified").join(name));
        assert!(made == recorded, "{name} differs from what the models compute");
    }

    let export = std::fs::File::open(output.path().join("proofs.ndjson")).unwrap();
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    environment.load_lean_export(std::io::BufReader::new(export)).unwrap();
    let theorems = read(&root.join("verification/theorems.txt"));
    let required: Vec<String> = theorems.lines().map(str::to_owned).collect();
    assert!(required.len() > 20);
    // Only the usual axioms are permitted.
    let audit = AuditOptions { axioms: None, required };
    let options = CheckOptions { audit, ..CheckOptions::default() };
    let backends = |_: &_| {
        let ids = ["leanchecker", "nanoda", "llvtp"];
        Ok::<_, EnvError>(llvtp_kernel::backends(ids, Choice::Given(version)).unwrap())
    };
    let report = environment.check_with(backends, &options).unwrap();
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
    assert_eq!(report.checkers.len(), 3);
}
