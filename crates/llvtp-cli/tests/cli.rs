//! Runs the `llvtp` program.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use llvtp_kernel::Toolchain;
use llvtp4lean::TempDir;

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
    let core = fixture("core-4.37.0.ndjson");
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

    // A library in several files, of which the second needs the first.
    let mini = shell.path("mini.ndjson");
    let source = std::fs::read_to_string(&core).unwrap();
    let end = source.find("{\"thm\"").unwrap();
    std::fs::write(&mini, &source[..end]).unwrap();
    shell.expect(0, "import mini.ndjson -o first.llvtp --module-terms 200");
    let line = format!("import {core} --base first.llvtp -o second.llvtp --module-terms 200");
    let (out, _) = shell.expect(0, &line);
    let digest = imported.lines().next().unwrap().strip_prefix("module ").unwrap();
    assert!(out.contains(&format!("with base {digest}\n")), "{out}");
    let (info, _) = shell.expect(0, "info first.llvtp second.llvtp");
    assert!(info.starts_with(&format!("module {digest}\n")), "{info}");
    assert!(info.contains("\nmissing imports 0\n"), "{info}");
    shell.expect(0, "export first.llvtp second.llvtp -o both.ndjson");
    shell.expect(0, "import both.ndjson -o b.llvtp");
    assert_eq!(read("a.llvtp"), read("b.llvtp"));
    // Alone, it can be looked at but not used.
    let (info, _) = shell.expect(0, "info second.llvtp --decl funext");
    assert!(info.contains("axioms unknown"), "{info}");
    shell.expect(1, "diff second.llvtp a.llvtp");
    for line in ["export second.llvtp", "check second.llvtp", "export second.llvtp first.llvtp"] {
        let (_, err) = shell.expect(3, line);
        assert!(err.contains("second.llvtp") && err.contains("import"), "{err}");
    }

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
        "diff a",
        "info a --color",
        "check a --timeout 0",
        "check a --timeout 1 --timeout 2",
        "check a --require",
        "check a --backend other",
        "check a --max-memory 0",
        "check a --max-memory 1T",
        "import a -o b --max-memory",
        "import a -o b --module-terms 0",
        "certificate a",
        "term",
        "term type a",
        "term proof a b",
        "term equal a b c -o d",
        "term size a b",
        "term type a b --backend other",
    ] {
        let (out, err) = shell.expect(2, line);
        assert!(out.is_empty() && err.contains("Usage:"), "{line}");
    }
    let (_, err) = shell.expect(3, "info missing.llvtp");
    assert!(err.contains("missing.llvtp"), "{err}");

    shell.expect(0, &format!("import {} -o a.llvtp", fixture("core-4.37.0.ndjson")));
    let mut bytes = std::fs::read(shell.path("a.llvtp")).unwrap();
    let middle = bytes.len() / 2;
    bytes[middle] ^= 1;
    std::fs::write(shell.path("bad.llvtp"), bytes).unwrap();
    let (_, err) = shell.expect(3, "info bad.llvtp");
    assert!(err.contains("digest mismatch"), "{err}");

    // A command that fails leaves no output and no older file damaged.
    let before = std::fs::read(shell.path("a.llvtp")).unwrap();
    let core = fixture("core-4.37.0.ndjson");
    let (_, err) = shell.expect(3, &format!("import {core} -o a.llvtp --max-memory 10K"));
    assert!(err.contains("memory > 10240"), "{err}");
    shell.expect(3, "export bad.llvtp -o new.ndjson");
    assert_eq!(std::fs::read(shell.path("a.llvtp")).unwrap(), before);
    assert_eq!(std::fs::read_dir(shell.dir.path()).unwrap().count(), 2);
}

/// Everything but the comparison with other checkers works without Lean.
#[test]
fn proofs_are_checked_without_lean() {
    let shell = Shell::new();
    let check = |file: &str, status| {
        shell.expect(status, &format!("check {file} --backend llvtp --toolchain missing"))
    };
    let (out, err) = check(&fixture("core-4.37.0.ndjson"), 0);
    assert!(out.starts_with("accepted\n") && err.is_empty(), "{out}{err}");
    let version = env!("CARGO_PKG_VERSION");
    assert!(out.contains(&format!("\nchecker llvtp {version} (revision 3)\n")), "{out}");
    let (out, _) = check(&fixture("witness-acc-theorem.ndjson"), 0);
    assert!(out.contains(&format!("\nchecker llvtp {version} (revision 1)\n")), "{out}");
    let (out, err) = check(&fixture("forged-propext.ndjson"), 1);
    assert!(out.starts_with("refused\n") && err.contains("axiom `propext`"), "{out}{err}");

    // A proof under the rules of the older revision, relabelled.
    let source = std::fs::read_to_string(fixture("witness-acc-theorem.ndjson")).unwrap();
    let core = std::fs::read_to_string(fixture("core-4.37.0.ndjson")).unwrap();
    let relabelled = source.replacen(
        source.lines().next().unwrap(),
        core.lines().find(|line| line.starts_with("{\"meta\"")).unwrap(),
        1,
    );
    std::fs::write(shell.path("new.ndjson"), relabelled).unwrap();
    let (out, err) = check("new.ndjson", 1);
    assert!(out.starts_with("rejected\n"), "{out}{err}");
    assert!(err.contains("accTheorem: does not have its type"), "{err}");
}

/// Terms over the names `Nat` and `Nat.succ` and the numbers 4 and 5.
fn terms(shell: &Shell) {
    let core = std::fs::read_to_string(fixture("core-4.37.0.ndjson")).unwrap();
    let start = [
        core.lines().next().unwrap(),
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"succ"}}"#,
        r#"{"const":{"name":1,"us":[]},"ie":0}"#,
        r#"{"const":{"name":2,"us":[]},"ie":1}"#,
        r#"{"ie":2,"natVal":"4"}"#,
        r#"{"ie":3,"natVal":"5"}"#,
        r#"{"app":{"arg":2,"fn":1},"ie":4}"#,
        r#"{"app":{"arg":1,"fn":1},"ie":5}"#,
    ];
    let names = [("nat", 3), ("four", 5), ("five", 6), ("next", 7), ("bad", 8)];
    for (name, last) in names {
        std::fs::write(shell.path(name), start[..=last].join("\n") + "\n").unwrap();
    }
}

#[test]
fn questions_about_terms_are_answered() {
    let shell = Shell::new();
    terms(&shell);
    let core = fixture("core-4.37.0.ndjson");
    let yes = |line: &str| {
        let (out, err) = shell.expect(0, &format!("term {line} {core} --toolchain missing"));
        assert!(err.is_empty(), "{err}");
        out
    };
    assert_eq!(yes("equal next five"), "yes\n");
    let ty = yes("type next");
    assert!(ty.starts_with("{\"meta\"") && ty.contains("\"str\":\"Nat\""), "{ty}");
    assert_eq!(yes("type next -o type"), "yes\n");
    assert_eq!(std::fs::read_to_string(shell.path("type")).unwrap(), ty);
    assert_eq!(yes("equal type nat"), "yes\n");

    for (line, answer, reason) in [
        ("equal next four", "no\n", "the terms are not equal"),
        ("type bad", "no\n", ""),
        ("proof nat four", "no\n", "the statement is not a proposition"),
    ] {
        let (out, err) = shell.expect(1, &format!("term {line} {core}"));
        assert!(out == answer && err.contains(reason), "{line}: {out}{err}");
    }
    // Modules that are not accepted answer nothing.
    let forged = fixture("forged-nat-add.ndjson");
    let (out, err) = shell.expect(1, &format!("term equal next five {forged}"));
    assert!(out == "modules refused\n" && err.contains("`Nat.add`"), "{out}{err}");
    let (_, err) = shell.expect(3, &format!("term type {core} {core}"));
    assert!(err.contains("not a declaration"), "{err}");
}

#[test]
fn proofs_are_checked() {
    if let Err(error) = Toolchain::find("4.37.0") {
        assert!(std::env::var_os("LLVTP_REQUIRE_TOOLCHAINS").is_none(), "{error}");
        eprintln!("SKIPPED: {error}");
        return;
    }
    let shell = Shell::new();
    shell.expect(0, &format!("import {} -o a.llvtp", fixture("core-4.37.0.ndjson")));
    let line = "check a.llvtp --cross-check --require funext --certificate a.cert";
    let (out, err) = shell.expect(0, line);
    assert!(out.starts_with("accepted\n") && err.is_empty(), "{out}{err}");
    for checker in ["leanchecker 4.37.0", "llvtp 0.", "nanoda 0.4.31"] {
        assert!(out.contains(&format!("\nchecker {checker}")), "{out}");
    }
    assert!(out.contains("axiom sorryAx") && out.contains("(not permitted, but unused;"), "{out}");
    shell.expect(0, "certificate a.llvtp a.cert");
    let forged = fixture("forged-nat-add.ndjson");
    shell.expect(1, &format!("certificate {forged} a.cert"));

    // nanoda follows an older revision.
    let (out, err) = shell.expect(1, "check a.llvtp --backend nanoda");
    assert!(out.starts_with("unsupported\n") && err.contains("revision 1, not 3"), "{out}{err}");
    shell.expect(0, "check a.llvtp --backend nanoda --allow-other-revision --certificate b.cert");
    let (out, _) = shell.expect(0, "certificate a.llvtp b.cert");
    assert!(out.contains("none of its checkers implements revision 3\n"), "{out}");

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

    // The certificate is about declarations, not about files.
    let core = fixture("core-4.37.0.ndjson");
    shell.expect(0, &format!("import {core} -o parts.llvtp --module-terms 100"));
    shell.expect(0, "certificate parts.llvtp a.cert");
    let (out, _) = shell.expect(0, "check parts.llvtp --cross-check --max-memory 4M");
    assert!(out.starts_with("accepted\n"), "{out}");
}
