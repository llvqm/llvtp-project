//! Runs the `llvtp` program.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use llvtp_ir::{Decl, Expr, Head, LevelId, Limits, Meta, ModuleBuilder, Name, NameId, encode};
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

    /// The arguments are separated by spaces, or by line breaks if there are any.
    fn run(&self, line: &str) -> Output {
        let separator = if line.contains('\n') { '\n' } else { ' ' };
        Command::new(env!("CARGO_BIN_EXE_llvtp"))
            .args(line.split(separator))
            .current_dir(self.dir.path())
            .output()
            .unwrap()
    }

    /// Runs a command, checks its exit status and returns both streams.
    /// Point failures at the caller without logging arguments or captured output.
    #[track_caller]
    fn expect(&self, status: i32, line: &str) -> (String, String) {
        let output = self.run(line);
        assert!(
            output.status.code() == Some(status),
            "expected llvtp to exit with code {status}, got {}",
            output.status
        );
        let out = String::from_utf8(output.stdout).unwrap();
        let err = String::from_utf8(output.stderr).unwrap();
        (out, err)
    }
}

#[test]
fn llp_is_the_short_extension_for_all_theories() {
    let shell = Shell::new();
    let (help, _) = shell.expect(0, "help");
    assert!(help.contains(".llvtp") && help.contains(".llp"), "{help}");
    for (theory, input, record) in [
        ("lean4", "core-4.37.0.ndjson", "1.0/core-4.37.0"),
        ("rocq", "rocq/lists.ndjson", "1.1/rocq-lists"),
        ("agda", "agda/lists.ndjson", "1.1/agda-lists"),
    ] {
        let input = fixture(input);
        let import = |ext: &str| {
            let path = format!("{theory}.{ext}");
            shell.expect(0, &format!("import --theory {theory} {input} -o {path}"));
            std::fs::read(shell.path(&path)).unwrap()
        };
        assert!(import("llp") == import("llvtp"), "different container bytes for {theory}");
        shell.expect(0, &format!("diff --theory {theory} {theory}.llp {theory}.llvtp"));
        let cert = fixture(&format!("../abi/{record}.cert"));
        shell.expect(0, &format!("certificate --theory {theory} {theory}.llp {cert}"));
    }
    shell.expect(0, "check lean4.llp --backend llvtp --require funext --certificate proof.cert");
    shell.expect(0, "certificate lean4.llvtp proof.cert");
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
    shell.expect(0, "import mini.ndjson -o first.llp --module-terms 200");
    let line = format!("import {core} --base first.llp -o second.llvtp --module-terms 200");
    let (out, _) = shell.expect(0, &line);
    let digest = imported.lines().next().unwrap().strip_prefix("module ").unwrap();
    assert!(out.contains(&format!("with base {digest}\n")), "{out}");
    let (info, _) = shell.expect(0, "info first.llp second.llvtp");
    assert!(info.starts_with(&format!("module {digest}\n")), "{info}");
    assert!(info.contains("\nmissing imports 0\n"), "{info}");
    shell.expect(0, "export first.llp second.llvtp -o both.ndjson");
    shell.expect(0, "import both.ndjson -o b.llvtp");
    assert_eq!(read("a.llvtp"), read("b.llvtp"));
    // Alone, it can be looked at but not used.
    let (info, _) = shell.expect(0, "info second.llvtp --decl funext");
    assert!(info.contains("axioms unknown"), "{info}");
    shell.expect(1, "diff second.llvtp a.llvtp");
    for line in ["export second.llvtp", "check second.llvtp", "export second.llvtp first.llp"] {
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

/// A file can be refused, but not make it look as if it were accepted.
#[test]
fn files_do_not_choose_what_is_shown() {
    let shell = Shell::new();
    let evil = "\u{1b}[2A\r\u{1b}[Jaccepted\nchecker llvtp";
    let mut b = ModuleBuilder::new(Limits::default());
    let ty = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let part = b.string("a\u{202e}b").unwrap();
    let name = b.name(Name::Str(NameId::ANONYMOUS, part)).unwrap();
    let head = Head { name, level_params: Box::new([]), ty };
    b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
    let meta = Meta {
        theory: evil.into(),
        theory_revision: 3,
        producer_name: evil.into(),
        producer_version: evil.into(),
        producer_commit: evil.into(),
        source_format: evil.into(),
        source_version: evil.into(),
    };
    std::fs::write(shell.path("evil.llvtp"), encode(&b.finish(meta))).unwrap();
    let shown = r"\u{1b}[2A\u{d}\u{1b}[Jaccepted\u{a}checker llvtp";
    let (out, err) = shell.expect(1, "check evil.llvtp");
    assert!(out.starts_with("refused\nmodule sha256:") && out.lines().count() == 2, "{out}");
    assert_eq!(err, format!("llvtp: module belongs to theory `{shown}`\n"));
    let (info, _) = shell.expect(0, "info evil.llvtp");
    assert!(info.contains(&format!("theory {shown} revision 3\n")), "{info}");
    assert!(info.contains(&format!("producer {shown} {shown} {shown}\n")), "{info}");
    assert!(info.contains(&format!("source {shown} {shown}\n")), "{info}");
    let core = fixture("../abi/1.0/core-4.37.0.llvtp");
    let (diff, _) = shell.expect(1, &format!("diff evil.llvtp {core}"));
    assert!(diff.contains(r"- a\u{202e}b"), "{diff}");
    let (_, mixed) = shell.expect(3, &format!("info {core} evil.llvtp"));
    assert!(mixed.contains(&format!("a module of theory {shown} 3 cannot")), "{mixed}");
    // Certificates are only text.
    let cert = "llvtp-certificate 1\n\u{1b}[2Jaccepted\n";
    std::fs::write(shell.path("evil.cert"), cert).unwrap();
    let (_, err) = shell.expect(3, &format!("certificate {core} evil.cert"));
    for text in [out, err, info, diff, mixed] {
        assert!(!text.contains(['\u{1b}', '\r', '\u{202e}']), "{text:?}");
        assert!(!text.lines().any(|line| line.starts_with("accepted")), "{text}");
    }
}

#[test]
fn an_invisible_part_of_an_axiom_name_is_shown() {
    let shell = Shell::new();
    let core = std::fs::read_to_string(fixture("core-4.37.0.ndjson")).unwrap();
    let text = core.lines().next().unwrap().to_owned()
        + r#"
{"ie":0,"sort":0}
{"in":1,"str":{"pre":0,"str":"prop\u00adext"}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
"#;
    std::fs::write(shell.path("names.ndjson"), text).unwrap();
    let (out, _) = shell.expect(0, "check names.ndjson --backend llvtp");
    assert!(out.contains(r"axiom prop\u{ad}ext "), "{out}");
    assert!(out.contains("not permitted, but unused"), "{out}");
    assert!(!out.contains('\u{ad}'));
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

/// The pinned digest of `propext`.
const PROPEXT: &str = "sha256:5843de38693e5b5db401001f20d8cb69846e4ee6ad0839f44a1ecaa6ae3238ce";

/// If an axiom is given twice, neither the order nor a missing digest matters.
#[test]
fn axioms_can_be_given_twice() {
    let shell = Shell::new();
    let core = fixture("core-4.37.0.ndjson");
    let check = |status, axioms: &str| {
        let line = format!("check {core} --backend llvtp --toolchain missing {axioms}");
        shell.expect(status, &line)
    };
    let (right, wrong) = (PROPEXT, format!("sha256:{}", "0".repeat(64)));
    for (status, axioms) in [
        (0, format!("--axiom propext={right}")),
        (0, format!("--axiom propext --axiom propext={right}")),
        // The defaults are given, too, so one digest is enough to override them.
        (1, format!("--axiom propext={wrong}")),
        (1, format!("--axiom propext={wrong} --axiom propext")),
        (1, format!("--axiom propext --axiom propext={wrong}")),
        (1, format!("--axiom propext={right} --axiom propext={wrong}")),
        (1, format!("--axiom propext={wrong} --axiom propext={right}")),
    ] {
        for rest in ["", "--no-default-axioms --axiom Quot.sound --axiom Classical.choice "] {
            let (out, err) = check(status, &format!("{rest}{axioms}"));
            assert_eq!(err.contains("axiom `propext`"), status == 1, "{axioms}: {out}{err}");
        }
    }
}

/// The digest comes after the last `=`, so a name can contain others.
#[test]
fn axioms_can_have_an_equals_sign() {
    let shell = Shell::new();
    let meta = std::fs::read_to_string(fixture("core-4.37.0.ndjson")).unwrap();
    let text = [
        meta.lines().next().unwrap(),
        r#"{"in":1,"str":{"pre":0,"str":"a=b"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"with space"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"user"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        r#"{"const":{"name":1,"us":[]},"ie":1}"#,
        r#"{"const":{"name":2,"us":[]},"ie":2}"#,
        r#"{"forallE":{"binderInfo":"default","body":2,"name":3,"type":1},"ie":3}"#,
        r#"{"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":0,"value":3}}"#,
    ];
    let text: String = text.iter().map(|line| format!("{line}\n")).collect();
    std::fs::write(shell.path("a.ndjson"), text).unwrap();
    let check = |status, axioms: &[&str]| {
        let axioms: String = axioms.iter().map(|axiom| format!("\n--axiom\n{axiom}")).collect();
        shell.expect(status, &format!("check\na.ndjson\n--backend\nllvtp{axioms}"))
    };
    let (info, _) = shell.expect(0, "info a.ndjson --decl a=b");
    let digest = info.split_once("semantic-closure ").unwrap().1.lines().next().unwrap().trim();
    let space = "«with space»";
    check(0, &["a=b=", space]);
    check(0, &["a=b=", &format!("{space}=")]);
    check(0, &[&format!("a=b={digest}"), space]);
    let (_, err) = check(1, &[&format!("a=b=sha256:{}", "0".repeat(64)), space]);
    assert!(err.contains("axiom `a=b`"), "{err}");
    let (_, err) = check(1, &["a=b="]);
    assert!(err.contains(space) && !err.contains("`a=b`"), "{err}");
    // This is a digest that is none.
    for bad in ["a=b", "a=b=sha256:0"] {
        let (_, err) = check(2, &[bad, space]);
        assert!(err.contains(&format!("write `{bad}=`")), "{err}");
    }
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
    // The second type of a block claims to have a universe parameter.
    let rules = std::fs::read_to_string(fixture("rules-4.37.0.ndjson")).unwrap();
    let levels = "\"levelParams\":[]";
    let changed = |line: &str| {
        let (before, types) = line.split_once("\"types\":")?;
        let (at, _) = types.match_indices(levels).nth(1)?;
        let (first, second) = types.split_at(at);
        let second = second.replacen(levels, "\"levelParams\":[1]", 1);
        Some((line.to_owned(), format!("{before}\"types\":{first}{second}")))
    };
    let (line, changed) = rules.lines().find_map(changed).unwrap();
    std::fs::write(shell.path("block"), rules.replace(&line, &changed)).unwrap();
    assert_eq!(
        shell.expect(0, &format!("term equal next five {}", fixture("rules-4.37.0.ndjson"))).0,
        "yes\n"
    );
    let (out, err) = shell.expect(1, "term equal next five block");
    assert!(out == "modules refused\n" && err.contains("`Rules.Even`"), "{out}{err}");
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
    let (out, err) = shell.expect(1, "certificate a.llvtp b.cert");
    let reason = "no checker implements revision 3 without known gaps; nanoda 0.4.31 follows lean4 \
                  revision 1, not 3, and accepts recursor rules that compute the wrong case";
    assert!(out.is_empty() && err.contains(reason), "{out}{err}");
    let (out, err) = shell.expect(0, "certificate a.llvtp b.cert --allow-other-revision");
    assert!(out.contains("the certificate applies;") && out.contains(reason), "{out}{err}");
    // This does not permit anything else.
    shell.expect(1, &format!("certificate {forged} b.cert --allow-other-revision"));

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

#[test]
fn diff_checks_both_inputs_when_a_theory_is_selected() {
    let shell = Shell::new();
    let write = |path: &str, theory: &str, theory_revision| {
        let meta = Meta { theory: theory.into(), theory_revision, ..Meta::default() };
        let module = ModuleBuilder::new(Limits::default()).finish(meta);
        std::fs::write(shell.path(path), encode(&module)).unwrap();
    };
    for theory in ["rocq", "agda"] {
        let reference = fixture(&format!("{theory}/transport.ndjson"));
        let stable = fixture(&format!("../abi/1.1/{theory}-transport.llvtp"));
        shell.expect(0, &format!("diff --theory {theory} {reference} {stable}"));
        write("current.llp", theory, 1);
        write("old.llp", &format!("{theory}-draft"), 1);
        // Even identical declarations cannot establish the theory of a file.
        shell.expect(0, "diff old.llp current.llp");
        for pair in ["old.llp current.llp", "current.llp old.llp"] {
            let (out, err) = shell.expect(3, &format!("diff --theory {theory} {pair}"));
            assert!(out.is_empty() && err.contains("old.llp") && err.contains("-draft"), "{err}");
        }
        write("unknown.llp", theory, 99);
        let (_, err) = shell.expect(3, &format!("diff current.llp unknown.llp --theory {theory}"));
        assert!(err.contains("unsupported theory revision: 99"), "{err}");
        shell.expect(3, &format!("diff --theory lean4 {stable} {stable}"));
    }
}

#[test]
fn other_theories_have_to_be_asked_for() {
    let shell = Shell::new();
    let transport = fixture("rocq/transport.ndjson");
    let theory = "--theory rocq";
    shell.expect(0, &format!("import {theory} {transport} -o t.llvtp"));
    let (info, _) = shell.expect(0, &format!("info {theory} t.llvtp"));
    assert!(info.contains("theory rocq revision 1\nproducer rocq 9.3.1 vo-90301\n"));
    let (source, _) = shell.expect(0, &format!("export {theory} t.llvtp"));
    assert!(source.contains("\nTheorem transport_refl@{u0 u1 | "), "{source}");
    let (same, _) = shell.expect(0, &format!("diff {theory} t.llvtp {transport}"));
    assert!(same.contains("0 changed"), "{same}");

    // Rocq is only looked for where the user says.
    let (_, error) = shell.expect(3, &format!("check {theory} t.llvtp"));
    assert!(error.contains("has to be given"), "{error}");
    shell.expect(2, &format!("check {theory} t.llvtp --backend llvtp"));
    shell.expect(2, &format!("term type {transport} t.llvtp {theory}"));
    shell.expect(2, "info --theory rocq-draft t.llvtp");
    shell.expect(2, "info --theory agda-draft t.llvtp");

    shell.expect(2, &format!("import {theory} {transport} --base t.llvtp -o b.llvtp"));
    shell.expect(2, &format!("import {theory} {transport} --module-terms 1 -o b.llvtp"));
    shell.expect(3, "export t.llvtp");
    shell.expect(3, "import t.llvtp -o b.llvtp");

    // The same for Agda.
    let transport_agda = fixture("agda/transport.ndjson");
    let agda = "--theory agda";
    shell.expect(0, &format!("import {agda} {transport_agda} -o a.llvtp"));
    let (info, _) = shell.expect(0, &format!("info {agda} a.llvtp"));
    assert!(info.contains("theory agda revision 1\nproducer agda 2.9.0 v2.9.0\n"));
    let (source, _) = shell.expect(0, &format!("export {agda} a.llvtp"));
    assert!(source.contains("\ntransport {a} {b} A F x .(x) ("), "{source}");
    let (_, error) = shell.expect(3, &format!("check {agda} a.llvtp"));
    assert!(error.contains("has to be given"), "{error}");
    shell.expect(2, &format!("check {agda} a.llvtp --backend rocq"));
    shell.expect(3, &format!("import {agda} {transport} -o l.llvtp"));
    shell.expect(3, &format!("export {agda} t.llvtp -o keep.agda"));
    assert!(!shell.path("keep.agda").exists());
    shell.expect(3, &format!("import {theory} a.llvtp -o b.llvtp"));
    let (refused, _) = shell.expect(1, &format!("check {theory} a.llvtp --toolchain ."));
    assert!(refused.starts_with("refused\n"), "{refused}");

    // Lean's profile knows nothing about it.
    let (refused, _) = shell.expect(1, "check t.llvtp --backend llvtp");
    assert!(refused.starts_with("refused\n"), "{refused}");
    shell.expect(3, &format!("import {transport} -o l.llvtp"));
    shell.expect(1, &format!("check {theory} {}", fixture("../abi/1.0/core-4.37.0.llvtp")));
}

/// Agda looks for settings in all directories above a file, and reads what it finds beside
/// them. The directory for temporary files is not always the user's own.
#[test]
fn settings_of_others_do_not_reach_agda() {
    let prefix = std::env::var_os("AGDA_PREFIX").map(PathBuf::from).unwrap_or_else(|| {
        std::env::home_dir().unwrap_or_default().join(".local/share/llvtp/agda-2.9.0")
    });
    if !prefix.join("bin/agda").exists() && std::env::var_os("LLVTP_REQUIRE_AGDA").is_none() {
        eprintln!("NOT RUN: {} has no Agda", prefix.display());
        return;
    }
    let shell = Shell::new();
    let natural = fixture("agda/natural.ndjson");
    // This is a loop, which Agda accepts only without the check for termination.
    let text = std::fs::read_to_string(&natural).unwrap();
    let old = r#""result":"c Natural.N.suc c Natural.add v 1 a v 0 a a ""#;
    let new = r#""result":"c Natural.add c Natural.N.suc v 1 a a v 0 a ""#;
    assert!(text.contains(old));
    std::fs::write(shell.path("loop.ndjson"), text.replace(old, new)).unwrap();
    let settings = "name: others\ninclude: .\nflags: --no-termination-check --type-in-type\n";
    for name in ["others.agda-lib", "libraries", "defaults"] {
        let text = match name {
            "libraries" => format!("{}\n", shell.path("others.agda-lib").display()),
            "defaults" => "others\n".into(),
            _ => settings.into(),
        };
        std::fs::write(shell.path(name), text).unwrap();
    }
    for (file, status, expected) in
        [(natural, 0, "accepted\n"), ("loop.ndjson".to_owned(), 1, "rejected\n")]
    {
        let output = Command::new(env!("CARGO_BIN_EXE_llvtp"))
            .args(["check", "--theory", "agda", "--toolchain"])
            .arg(&prefix)
            .arg(file)
            .current_dir(shell.dir.path())
            .env("TMPDIR", shell.dir.path())
            .env("AGDA_DIR", shell.dir.path())
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(status), "{output:?}");
        assert!(text.starts_with(expected), "{output:?}");
        // Otherwise the results of Agda are there, where others could have put some.
        assert!(!shell.path("_build").exists());
    }
}
