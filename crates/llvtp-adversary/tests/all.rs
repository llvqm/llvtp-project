//! Compares LLVTP's checker with `leanchecker` and nanoda. This needs the Lean
//! toolchains.

use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use llvtp_adversary::attacks::attacks;
use llvtp_adversary::judge::{Answer, Others, STACK, difference, llvtp, modules};
use llvtp_adversary::source::Source;
use llvtp_adversary::{KINDS, case};
use llvtp_kernel::{
    Backend, CheckOptions, Environment, LeanChecker, LoadOptions, Nanoda, Native, Outcome,
    Toolchain,
};
use llvtp_theory::Manifest;

/// The attacks that nanoda 0.4.31 does not notice. The second is a proof of `False`.
/// `docs/wrong-proofs.md` explains them.
const UNNOTICED: [&str; 6] = [
    "empty type in an undeclared universe",
    "proof that computes the wrong case",
    "constructor with an equal level",
    "quotient with exchanged constants",
    "quotient with exchanged universes",
    "type with a redefined note in its recursor",
];

/// The attacks that `leanchecker` does not notice. They misstate something about one
/// of several types, which it takes from another one. The audit refuses them.
const UNNOTICED_BY_LEAN: [&str; 3] = [
    "block with a parameter in the other type",
    "block with a universe parameter in the other type",
    "block with types in another order",
];

fn source(name: &str) -> Source {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    Source::new(&std::fs::read_to_string(dir.join(name)).unwrap())
}

/// A release of Lean, or `None` if it is not installed. Set
/// `LLVTP_REQUIRE_TOOLCHAINS` to make a missing one an error.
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

/// The other checkers for a revision, if they are installed.
fn others(revision: u32) -> Option<Others> {
    let lean = toolchain(if revision == 1 { "4.36.0" } else { "4.37.0" })?;
    let nanoda = toolchain("4.37.0")?;
    Some(Others { lean: LeanChecker::new(lean).unwrap(), nanoda: Nanoda::new(nanoda).unwrap() })
}

/// Asks all checkers about an export. There is no answer if it cannot be read, or if
/// it is so much work that the others would take long as well.
fn ask(others: &Others, export: &str, revision: u32) -> Option<[Answer; 3]> {
    let modules = modules(&Manifest::lean4(), export).ok()?;
    let own = llvtp(&modules, revision);
    if matches!(own, Answer::Unknown(_)) {
        return None;
    }
    let [lean, nanoda] = others.ask(&modules);
    Some([own, lean, nanoda])
}

/// Calls a function for the numbers below `count`, several at the same time.
fn for_all(count: usize, work: impl Fn(usize) + Sync) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            let work = || loop {
                match next.fetch_add(1, Ordering::Relaxed) {
                    number if number < count => work(number),
                    _ => break,
                }
            };
            std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, work).unwrap();
        }
    });
}

fn attacks_are_noticed(revision: u32) {
    let Some(others) = others(revision) else { return };
    let attacks = attacks(&source("attacks-4.37.0.ndjson"));
    let unnoticed = Mutex::new([Vec::new(), Vec::new()]);
    for_all(attacks.len(), |number| {
        let attack = &attacks[number];
        let Some([own, lean, nanoda]) = ask(&others, &attack.export, revision) else { return };
        for (at, answer) in [lean, nanoda].into_iter().enumerate() {
            if own == Answer::Accepted {
                assert_eq!(answer, own, "{}", attack.name);
            } else if answer == Answer::Accepted {
                unnoticed.lock().unwrap()[at].push(attack.name.clone());
            }
        }
    });
    let expected = [&UNNOTICED_BY_LEAN[..], &UNNOTICED];
    for (mut unnoticed, expected) in unnoticed.into_inner().unwrap().into_iter().zip(expected) {
        unnoticed.sort_unstable();
        let mut expected = expected.to_vec();
        expected.sort_unstable();
        assert_eq!(unnoticed, expected);
    }
}

#[test]
fn attacks_are_noticed_in_revision_1() {
    attacks_are_noticed(1);
}

#[test]
fn attacks_are_noticed_in_revision_3() {
    attacks_are_noticed(3);
}

/// The manifest lists what nanoda does not notice, so it is not enough alone.
#[test]
fn nanoda_alone_does_not_prove_false() {
    let attacks = attacks(&source("attacks-4.37.0.ndjson"));
    let manifest = Manifest::lean4();
    // The modules say that they come from Lean 4.36.0, whose rules nanoda follows.
    let release = manifest.releases.iter().find(|release| release.version == "4.36.0").unwrap();
    let new = manifest.releases.iter().find(|release| release.version == "4.37.0").unwrap();
    for version in ["4.35.0", "4.36.0", "4.37.0"] {
        let Some(toolchain) = toolchain(version) else { return };
        let nanoda = Nanoda::new(toolchain).unwrap();
        let known = manifest.checker("nanoda", nanoda.version(), 1).unwrap();
        for (name, gap) in [
            (UNNOTICED[0], "undeclared universe parameters in the type of an inductive type"),
            (UNNOTICED[1], "recursor rules that compute the wrong case"),
        ] {
            assert!(known.gaps.iter().any(|known| known == gap), "{version}: {gap}");
            let attack = attacks.iter().find(|attack| attack.name == name).unwrap();
            let export = attack.export.replacen(&new.version, &release.version, 1);
            let export = export.replacen(&new.commit, &release.commit, 1);
            let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
            environment.load_lean_export(export.as_bytes()).unwrap();
            let check = |backends: &[&dyn Backend], allow_other_revision| {
                let options = CheckOptions { allow_other_revision, ..CheckOptions::default() };
                environment.check(backends, &options).unwrap()
            };
            let alone = check(&[&nanoda], false);
            assert_eq!(alone.outcome, Outcome::Unsupported, "{version}: {name}");
            assert!(alone.certificate.is_none() && alone.diagnostics[0].contains(gap));
            assert_eq!(check(&[&nanoda], true).outcome, Outcome::Accepted, "{version}: {name}");
            let both = check(&[&nanoda, &Native], false);
            assert_eq!(both.outcome, Outcome::Disagreement, "{version}: {name}");
            assert!(both.certificate.is_none());
        }
    }
}

/// The program says who gave which answer.
#[test]
fn comparisons_name_all_checkers() {
    if toolchain("4.37.0").is_none() {
        return;
    }
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_llvtp-adversary"))
        .arg(source.join("rules-4.37.0.ndjson"))
        .args(["--kind", "universes", "--count", "40", "--all"])
        .output()
        .unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(0), "{text}");
    for expected in [
        "\nanswers of llvtp, lean and nanoda (A",
        " AAA  universes",
        " RRR  universes",
        "\ndifferences:\n",
        " 0 unexpected differences,",
        // This is a known difference.
        "only nanoda accepts: RRA case ",
        "\n    llvtp: R ",
        "\n    lean: R ",
        "\n    nanoda: A ",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
}

/// These are the first cases of those in `wrong-proofs.txt`.
#[test]
fn checkers_agree_on_wrong_proofs() {
    let source = source("rules-4.37.0.ndjson");
    for revision in [1, 3] {
        let Some(others) = others(revision) else { return };
        for_all(300, |number| {
            let (kind, name) = KINDS[number % KINDS.len()];
            let case = case(&source, kind, 0, (number / KINDS.len()) as u64);
            let Some(answers) = ask(&others, &case.export, revision) else { return };
            if let Some((what, known)) = difference(case.wrong, &answers) {
                assert!(known, "{what}: {name} {number}, {}: {answers:?}", case.what);
            }
        });
    }
}
