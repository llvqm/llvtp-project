//! Runs the `llvtp` program.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use llvtp_kernel::{TempDir, Toolchain};

fn fixture(name: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    dir.join(name).to_str().unwrap().to_owned()
}

struct Shell {
    dir: TempDir,
}

impl Shell {
    fn new() -> Self {
        Self { dir: TempDir::new().unwrap() }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    fn run(&self, line: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_llvtp"))
            .args(line.split(' '))
            .current_dir(self.dir.path())
            .output()
            .unwrap()
    }

    /// Runs a command, checks its exit status and returns both streams.
    fn expect(&self, status: i32, line: &str) -> (String, String) {
        let output = self.run(line);
        let out = String::from_utf8(output.stdout).unwrap();
        let err = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(status), "llvtp {line}\n{out}{err}");
        (out, err)
    }
}

#[test]
fn modules_can_be_converted_and_compared() {
    let shell = Shell::new();
    let core = fixture("core-4.37.1.ndjson");
    let (imported, _) = shell.expect(0, &format!("import {core} -o a.llvtp"));
    assert!(imported.contains("module sha256:"));
    shell.expect(0, "export a.llvtp -o a.ndjson");
    shell.expect(0, "import a.ndjson -o b.llvtp");
    let read = |name| std::fs::read(shell.path(name)).unwrap();
    assert_eq!(read("a.llvtp"), read("b.llvtp"));
    let (text, _) = shell.expect(0, "export a.llvtp");
    assert_eq!(text.as_bytes(), read("a.ndjson"));

    let (info, _) = shell.expect(0, "info a.llvtp");
    assert!(info.contains("theory lean4 revision 3\n"), "{info}");
    let (info, _) = shell.expect(0, "info a.llvtp --decl funext --decl Nat.zero");
    assert!(info.contains("theorem funext\n") && info.contains("  axiom Quot.sound\n"), "{info}");
    assert!(info.contains("inductive Nat.zero\n"), "{info}");
    shell.expect(1, "info a.llvtp --decl Nat.missing");

    let older = fixture("core-4.35.0.ndjson");
    let (same, _) = shell.expect(0, &format!("diff {older} a.llvtp"));
    assert!(same.contains("0 removed, 0 added, 0 changed\n"), "{same}");
    let forged = fixture("forged-nat-add.ndjson");
    let (different, _) = shell.expect(1, &format!("diff a.llvtp {forged}"));
    assert!(different.contains("\n! Nat.add\n") && different.contains("- funext\n"));
}

#[test]
fn problems_have_their_own_exit_statuses() {
    let shell = Shell::new();
    for line in [
        "frobnicate",
        "import x",
        "info",
        "info a b",
        "info a --color",
        "check a --timeout 0",
        "check a --timeout 1 --timeout 2",
        "check a --require",
    ] {
        let (out, err) = shell.expect(2, line);
        assert!(out.is_empty() && err.contains("Usage:"), "{line}");
    }
    let (_, err) = shell.expect(3, "info missing.llvtp");
    assert!(err.contains("missing.llvtp"), "{err}");

    shell.expect(0, &format!("import {} -o a.llvtp", fixture("core-4.37.1.ndjson")));
    let mut bytes = std::fs::read(shell.path("a.llvtp")).unwrap();
    let middle = bytes.len() / 2;
    bytes[middle] ^= 1;
    std::fs::write(shell.path("bad.llvtp"), bytes).unwrap();
    let (_, err) = shell.expect(3, "info bad.llvtp");
    assert!(err.contains("digest mismatch"), "{err}");
}

#[test]
fn proofs_are_checked() {
    if let Err(error) = Toolchain::find("4.37.1") {
        assert!(std::env::var_os("LLVTP_REQUIRE_TOOLCHAINS").is_none(), "{error}");
        eprintln!("SKIPPED: {error}");
        return;
    }
    let shell = Shell::new();
    shell.expect(0, &format!("import {} -o a.llvtp", fixture("core-4.37.1.ndjson")));
    let line = "check a.llvtp --cross-check --require funext --certificate a.cert";
    let (out, err) = shell.expect(0, line);
    assert!(out.starts_with("accepted\n") && err.is_empty(), "{out}{err}");
    assert!(out.contains("checker leanchecker 4.37.1") && out.contains("checker nanoda 0.4.31"));
    assert!(out.contains("axiom sorryAx") && out.contains("(not permitted, but unused;"), "{out}");
    shell.expect(0, "certificate a.llvtp a.cert");
    let forged = fixture("forged-nat-add.ndjson");
    shell.expect(1, &format!("certificate {forged} a.cert"));

    let refused = |line: &str, reason: &str| {
        let (out, err) = shell.expect(1, &format!("{line} --certificate no.cert"));
        assert!(out.starts_with("refused\n") && err.contains(reason), "{out}{err}");
        assert!(!shell.path("no.cert").exists());
    };
    refused(&format!("check {forged}"), "`Nat.add` is built into checkers");
    refused(&format!("check {}", fixture("forged-propext.ndjson")), "axiom `propext`");
    refused("check a.llvtp --require Nat.missing", "`Nat.missing` is not declared");
    refused("check a.llvtp --no-default-axioms --axiom propext", "`Quot.sound`");
    shell.expect(0, "check a.llvtp --no-default-axioms --axiom propext --axiom Quot.sound");
}
