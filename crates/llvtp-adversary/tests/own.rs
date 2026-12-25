//! What LLVTP's checker says about wrong proofs. This needs no toolchain.

use std::fmt::Write;
use std::path::Path;

use llvtp_adversary::attacks::attacks;
use llvtp_adversary::judge::{Answer, answers, details, difference, llvtp, modules};
use llvtp_adversary::source::{Draft, Expr, Source};
use llvtp_adversary::{KINDS, Kind, case, missing};
use llvtp_kernel::{CheckOptions, Environment, LoadOptions, Native, Outcome};
use llvtp_theory::Manifest;

const REVISIONS: [u32; 2] = [1, 3];

fn fixtures() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures")
}

fn source(name: &str) -> Source {
    Source::new(&std::fs::read_to_string(fixtures().join(name)).unwrap())
}

/// Compares with a record. With `LLVTP_RECORD=1`, writes the record.
fn compare(name: &str, found: &str) {
    let path = fixtures().join(name);
    if std::env::var_os("LLVTP_RECORD").is_some() {
        std::fs::write(&path, found).unwrap();
    }
    let recorded = std::fs::read_to_string(&path).unwrap();
    for (recorded, found) in recorded.lines().zip(found.lines()) {
        assert_eq!(recorded, found, "{name} differs");
    }
    assert_eq!(recorded.lines().count(), found.lines().count(), "{name} differs");
}

/// Every attack fails for the reason that is meant, and in all revisions.
#[test]
fn attacks_fail_for_the_right_reason() {
    let mut found = String::new();
    for attack in attacks(&source("attacks-4.37.0.ndjson")) {
        let answers = match modules(&Manifest::lean4(), &attack.export) {
            Ok(modules) => REVISIONS.map(|revision| {
                let answer = llvtp(&modules, revision);
                format!("{} {}", answer.letter(), answer.reason())
            }),
            Err(error) => [(); 2].map(|()| format!("- {error}")),
        };
        assert_eq!(answers[0], answers[1], "{}", attack.name);
        writeln!(found, "{}: {}", attack.name, answers[0].trim_end()).unwrap();
    }
    compare("attacks.txt", &found);
}

/// The whole way through LLVTP. The names of axioms are no help either.
#[test]
fn attacks_are_not_accepted() {
    let attacks = attacks(&source("attacks-4.37.0.ndjson"));
    let correct = std::fs::read_to_string(fixtures().join("attacks.txt")).unwrap();
    let is_correct = |name: &str| correct.lines().any(|line| line == format!("{name}: A"));
    let check = |export: &str| {
        let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
        environment.load_lean_export(export.as_bytes()).ok()?;
        Some(environment.check(&[&Native], &CheckOptions::default()).unwrap().outcome)
    };
    let mut accepted = 0;
    for attack in &attacks {
        if check(&attack.export) == Some(Outcome::Accepted) {
            assert!(is_correct(&attack.name), "{}", attack.name);
            accepted += 1;
        }
    }
    assert!(accepted > 10);

    // A proof of `False` from an axiom with a name that looks like a permitted one.
    let source = source("attacks-4.37.0.ndjson");
    let mut draft = Draft::new(&source);
    let [falsum, axiom] = ["False", "Attack.absurd'"].map(|path| {
        let name = source.name(path).unwrap();
        draft.add(Expr::Const(name, [].into()))
    });
    let claim = draft.theorem("claim", falsum, axiom);
    let export = draft.write(&[claim]);
    let line = export.lines().find(|line| line.contains("absurd'")).unwrap();
    let start = line.find(r#""str":{"#).unwrap();
    for name in ["propext", "Quot.sound", "Classical.choice", "sorryAx"] {
        let renamed = format!(r#"{}"str":{{"pre":0,"str":"{name}"}}}}"#, &line[..start]);
        assert_eq!(check(&export.replace(line, &renamed)), Some(Outcome::Refused), "{name}");
    }
}

/// The other checkers gave the same answers, except where `docs/wrong-proofs.md`
/// says so.
#[test]
fn answers_are_those_that_were_compared() {
    let source = source("rules-4.37.0.ndjson");
    let mut found = String::new();
    for (kind, name) in KINDS {
        let count = if kind == Kind::Damage { 4000 } else { 2000 };
        let [old, new] = REVISIONS.map(|revision| answers(&source, kind, revision, count));
        assert_eq!(old, new, "the revisions differ");
        writeln!(found, "{name} {}", new.1).unwrap();
        for line in new.0.as_bytes().chunks(100) {
            writeln!(found, "{}", str::from_utf8(line).unwrap()).unwrap();
        }
    }
    compare("wrong-proofs.txt", &found);
}

/// What the program answers if only LLVTP's checker is asked.
fn run_alone(export: &Path, arguments: &[&str]) -> (Option<i32>, String) {
    let (code, output, _) = run_with_errors(export, arguments);
    (code, output)
}

fn run_with_errors(export: &Path, arguments: &[&str]) -> (Option<i32>, String, String) {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_llvtp-adversary"))
        .arg(export)
        .arg("--alone")
        .args(arguments)
        .output()
        .unwrap();
    let [out, err] = [output.stdout, output.stderr].map(|text| String::from_utf8(text).unwrap());
    (output.status.code(), out, err)
}

/// The program must not report success if it did not compare anything.
#[test]
fn comparisons_without_cases_are_refused() {
    let run = |arguments: &[&str]| {
        let arguments = [&["--kind", "universes"], arguments].concat();
        run_alone(&fixtures().join("rules-4.37.0.ndjson"), &arguments)
    };
    for revision in ["1", "3"] {
        let (code, found) = run(&["--count", "5", "--jobs", "1", "--revision", revision]);
        assert_eq!(code, Some(0));
        assert!(found.contains("\n5 cases, 5 of them decided, 0 wrong cases accepted"), "{found}");
        // It has an answer for all of them, and nothing says that others have one, too.
        for expected in ["\nanswers of llvtp alone (A", "\n       3 A  ", "\n       2 R  "] {
            assert!(found.contains(expected), "{found}");
        }
        let without = ["lean", "nanoda", "AA", "RR", "?  ", "difference"];
        assert!(!without.iter().any(|word| found.contains(word)), "{found}");
    }
    for wrong in [["--jobs", "0"], ["--count", "0"], ["--revision", "0"], ["--revision", "2"]] {
        assert_eq!(run(&wrong), (Some(2), String::new()), "{wrong:?}");
    }
}

/// Nor if there are cases, but no answers.
#[test]
fn comparisons_without_answers_are_refused() {
    let text = std::fs::read_to_string(fixtures().join("rules-4.37.0.ndjson")).unwrap();
    let dir = llvtp4lean::TempDir::new().unwrap();
    let write = |name: &str, text: String| {
        let path = dir.path().join(name);
        std::fs::write(&path, text).unwrap();
        path
    };
    // LLVTP does not know the release, so it cannot read any case.
    let unknown = write("unknown.ndjson", text.replacen("4.37.0", "4.99.0", 1));
    assert_eq!(run_alone(&unknown, &["--count", "3"]), (Some(2), String::new()));
    assert_eq!(run_alone(&dir.path().join("absent"), &[]), (Some(2), String::new()));

    // Some damage cannot be read. If that is all, nothing was compared, but next to
    // other cases it does no harm.
    let genuine = fixtures().join("rules-4.37.0.ndjson");
    let source = Source::new(&text);
    let is_unreadable = |seed: &u64| {
        modules(&Manifest::lean4(), &case(&source, Kind::Damage, *seed, 0).export).is_err()
    };
    let seed = (0..2000).find(is_unreadable).unwrap().to_string();
    for (count, code) in [("1", 3), ("30", 0)] {
        let options = ["--kind", "damage", "--seed", &seed, "--count", count];
        let (found, text) = run_alone(&genuine, &options);
        assert_eq!(found, Some(code), "{text}");
        assert!(text.contains(" 0 wrong cases accepted"), "{text}");
        // One checker was asked, so there is one answer.
        assert!(text.contains(" -    damage") && !text.contains("--"), "{text}");
    }
}

/// Not every export has what programs are made of.
#[test]
fn missing_constants_are_named() {
    let core = fixtures().join("core-4.37.0.ndjson");
    for kinds in [&[][..], &["--kind", "damage", "--kind", "programs"]] {
        let arguments = [kinds, &["--count", "2", "--jobs", "1"]].concat();
        let (code, out, err) = run_with_errors(&core, &arguments);
        assert_eq!((code, out.as_str()), (Some(2), ""), "{err}");
        for part in ["core-4.37.0.ndjson: `programs` needs the constant `Nat.", "`--kind damage`"] {
            assert!(err.contains(part), "{err}");
        }
    }
    // Other kinds do not need them.
    for kind in ["damage", "universes"] {
        let (code, _) = run_alone(&core, &["--kind", kind, "--count", "20"]);
        assert_eq!(code, Some(0), "{kind}");
    }
    let everything = fixtures().join("rules-4.37.0.ndjson");
    assert_eq!(run_alone(&everything, &["--count", "9"]).0, Some(0));

    let text = std::fs::read_to_string(&core).unwrap();
    assert_eq!(missing(&Source::new(&text), Kind::Universes), None);
    let dir = llvtp4lean::TempDir::new().unwrap();
    let path = dir.path().join("few.ndjson");
    let meta = text.lines().next().unwrap();
    let axiom = r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#;
    let one = format!(
        "{meta}\n{{\"ie\":0,\"sort\":0}}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"a\"}}}}\n"
    );
    for (text, kind, code, reason) in [
        (format!("{meta}\n"), "damage", 2, "it declares nothing"),
        (format!("{one}{axiom}\n"), "damage", 0, ""),
        (format!("{one}{axiom}\n"), "universes", 2, "`universes` needs the constant `Eq`"),
    ] {
        std::fs::write(&path, text).unwrap();
        let (found, _, err) = run_with_errors(&path, &["--kind", kind, "--count", "20"]);
        assert_eq!(found, Some(code), "{err}");
        assert!(err.contains(reason), "{err}");
    }
}

/// A wrong case that is accepted is found without other checkers as well, and only those
/// that were asked are named.
#[test]
fn answers_are_named_after_who_gave_them() {
    let [yes, no] = [Answer::Accepted, Answer::Rejected("a\nreason".into())];
    let [alone, all] = [vec![yes.clone()], vec![yes.clone(), no.clone(), yes.clone()]];
    assert_eq!(details(&alone), "    llvtp: A \n");
    assert_eq!(details(&all), "    llvtp: A \n    lean: R a reason\n    nanoda: A \n");
    assert_eq!(difference(true, &alone), Some(("wrong, but accepted", false)));
    assert_eq!(difference(false, &alone), None);
    assert_eq!(difference(true, std::slice::from_ref(&no)), None);
    assert_eq!(difference(false, &all), Some(("LLVTP accepts what Lean rejects", false)));
}
