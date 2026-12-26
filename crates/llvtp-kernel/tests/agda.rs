//! Proofs from Agda. Those tests that need Agda 2.9.0 do nothing if it is not there,
//! unless `LLVTP_REQUIRE_AGDA` is set. `AGDA_PREFIX` says where it is.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use llvtp_ir::{Limits, ModuleDigests};
use llvtp_kernel::{
    Agda, Backend, Capabilities, CheckOptions, Environment, Job, LoadOptions, Outcome, Report,
    Verdict,
};
use llvtp_theory::Manifest;
use llvtp4agda::{EmitSource, Emitter, Source};

const TRANSPORT: &str = include_str!("../../../tests/fixtures/agda/transport.ndjson");
const NATURAL: &str = include_str!("../../../tests/fixtures/agda/natural.ndjson");
const TIMEOUT: Duration = Duration::from_secs(120);

fn prefix() -> PathBuf {
    std::env::var_os("AGDA_PREFIX").map(PathBuf::from).unwrap_or_else(|| {
        std::env::home_dir().unwrap_or_default().join(".local/share/llvtp/agda-2.9.0")
    })
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn agda() -> Option<&'static Agda> {
    static AGDA: OnceLock<Option<Agda>> = OnceLock::new();
    let start = || {
        let prefix = prefix();
        if !prefix.join("bin/agda").exists() && std::env::var_os("LLVTP_REQUIRE_AGDA").is_none() {
            eprintln!("NOT RUN: {} has no Agda", prefix.display());
            return None;
        }
        Some(Agda::new(&prefix).unwrap())
    };
    AGDA.get_or_init(start).as_ref()
}

fn load(text: &str) -> Environment {
    let mut environment = Environment::new(Manifest::agda(), LoadOptions::default());
    environment.load_prover_export(text.as_bytes()).unwrap();
    environment
}

/// Changes a text that is there exactly once.
fn change(text: &str, old: &str, new: &str) -> String {
    assert_eq!(text.matches(old).count(), 1, "{old}");
    text.replace(old, new)
}

/// An export with these declarations.
fn lines(declarations: &[&str]) -> String {
    let meta = NATURAL.split_once('\n').unwrap().0;
    let end = format!(r#"{{"end":{{"declarations":{}}}}}"#, declarations.len());
    [&[meta], declarations, &[&end]].concat().join("\n") + "\n"
}

fn check(environment: &Environment, backend: &dyn Backend) -> Report {
    environment.check(&[backend], &CheckOptions::default()).unwrap()
}

fn words(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Exports definitions of a source file with the script for users.
fn export(name: &str, text: &str, definitions: &[&str]) -> Result<String, String> {
    let temp = llvtp4lean::TempDir::new().unwrap();
    let dir = temp.path().canonicalize().unwrap();
    let [source, output] = [format!("{name}.agda"), "out.ndjson".into()].map(|file| dir.join(file));
    std::fs::write(&source, text).unwrap();
    let mut command = Command::new(root().join("scripts/agda_export.sh"));
    // Exercise a relative prefix from outside the project. The script changes
    // directories to run the prover and must keep the same installation.
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(prefix().canonicalize().unwrap(), dir.join("tools")).unwrap();
        command.current_dir(&dir).env("AGDA_PREFIX", "./tools");
    }
    let ran = command.arg(&output).arg(&source).args(definitions).output().unwrap();
    if ran.status.success() {
        Ok(std::fs::read_to_string(&output).unwrap())
    } else {
        assert!(!output.exists());
        Err(words(&String::from_utf8_lossy(&ran.stderr)))
    }
}

fn source(environment: &Environment) -> Source {
    let mut emitter = Box::new(Emitter::new());
    let mut bytes = Vec::new();
    environment.write_containers(&mut bytes).unwrap();
    let module = llvtp_ir::decode(&bytes, &Limits::default()).unwrap().module;
    let digests = ModuleDigests::compute(&module, &Limits::default()).unwrap();
    emitter.module(&module, &digests).unwrap();
    emitter.finish().unwrap()
}

/// The goal: what Agda made is stored, and Agda accepts it again with nothing else.
#[test]
fn transport_survives_the_round_trip() {
    let original = include_str!("../../../tests/fixtures/agda/Transport.agda");
    survives("Transport", original, &["transport-refl"], TRANSPORT);
}

/// The same with a recursive type, a recursive function and a proof by induction.
#[test]
fn addition_survives_the_round_trip() {
    let original = include_str!("../../../tests/fixtures/agda/Natural.agda");
    survives("Natural", original, &["add-zero"], NATURAL);
}

#[test]
fn lists_survive_the_round_trip() {
    let original = include_str!("../../../tests/fixtures/agda/Lists.agda");
    let fixture = include_str!("../../../tests/fixtures/agda/lists.ndjson");
    survives("Lists", original, &["first", "append-assoc"], fixture);
}

/// Constructors keep the two parameters in order, including in a field
/// of an earlier type. A function can still swap them in its result.
#[test]
fn two_parameters_survive_rechecking() {
    let Some(agda) = agda() else { return };
    let text = "
{-# OPTIONS --safe --without-K #-}
module Pairing where

data Pair (A B : Set) : Set where
  pair : A → B → Pair A B

data Pairs (A B : Set) : Set where
  empty : Pairs A B
  more : Pair A B → Pairs A B → Pairs A B

swap : {A B : Set} → Pair A B → Pair B A
swap (pair a b) = pair b a

flip : {A B : Set} → Pairs A B → Pairs B A
flip empty = empty
flip (more x xs) = more (swap x) (flip xs)
";
    let environment = load(&export("Pairing", text, &["flip"]).unwrap());
    let report = check(&environment, agda);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
}

fn survives(name: &str, original: &str, names: &[&str], fixture: &str) {
    let Some(agda) = agda() else { return };
    let exported = export(name, original, names).unwrap();
    assert!(exported == fixture, "the fixture is not what Agda makes of its source: {exported}");

    // Only the container goes on.
    let mut stored = Vec::new();
    load(&exported).write_containers(&mut stored).unwrap();
    let mut environment = Environment::new(Manifest::agda(), LoadOptions::default());
    environment.load_containers(&stored[..]).unwrap();
    let report = check(&environment, agda);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
    assert!(report.certificate.is_some());
    assert!(report.audit.unwrap().axioms.is_empty());

    // The names of variables come back as well, which the check does not require.
    let again = export(name, &source(&environment).text, names).unwrap();
    assert!(again == fixture, "{again}");
}

/// Each of these is rejected for the reason that it was made for.
#[test]
fn agda_rejects_what_was_changed() {
    let Some(agda) = agda() else { return };
    let clause = TRANSPORT.lines().nth(2).unwrap().split_once(r#""clauses":"#).unwrap().1;
    let equal = r#"c Agda.Builtin.Equality._≡_ v 4 A v 2 A v 1 a v 0 a "#;
    let without_match = r#"[{"variables":[{"name":"a","hidden":true,"type":"U "},{"name":"b","hidden":true,"type":"U "},{"name":"A","hidden":false,"type":"v 1 S "},{"name":"F","hidden":false,"type":"v 0 v 2 S p _ "},{"name":"x","hidden":false,"type":"v 1 "},{"name":"y","hidden":false,"type":"v 2 "},{"name":"e","hidden":false,"type":"EQUAL"},{"name":"u","hidden":false,"type":"v 3 v 2 a "}],"patterns":"v 7 v 6 v 5 v 4 v 3 v 2 v 1 v 0 ","kinds":"hhvvvvvv","result":"v 0 "}]}}"#;
    let call = r#""result":"c Natural.N.suc c Natural.add v 1 a v 0 a a ""#;
    let rest = "c Natural.suc-equal c Natural.add v 0 a c Natural.N.zero a a v 0 a \
                c Natural.add-zero v 0 a a ";
    let second = NATURAL.lines().nth(3).unwrap().split_once("},{\"variables\"").unwrap().1;
    for (what, text, tag, expected) in [
        (
            "transport uses `u` without a look at the equation",
            change(TRANSPORT, clause, &without_match.replace("EQUAL", equal)),
            "UnequalTerms",
            "x and y are not equal at type A",
        ),
        (
            "the theorem is about `x` instead of `u`",
            change(TRANSPORT, "v 0 a a v 0 a p u p x", "v 0 a a v 1 a p u p x"),
            "UnequalTypes",
            "A is not a subtype of F x",
        ),
        (
            "the argument of the recursive call does not get smaller",
            change(NATURAL, call, &call.replace("v 1 a", "c Natural.N.suc v 1 a a")),
            "TerminationIssue",
            "Problematic call: add (suc n) m",
        ),
        (
            "the proof by induction uses itself for the same number",
            change(NATURAL, rest, "c Natural.add-zero c Natural.N.suc v 0 a a "),
            "TerminationIssue",
            "Problematic call: add-zero (suc n)",
        ),
        // The function is right, but not the theorem.
        (
            "a clause of the addition is another one",
            change(NATURAL, call, r#""result":"c Natural.add v 1 a v 0 a ""#),
            "UnequalTerms",
            "not equal at type N",
        ),
        (
            "a clause of the addition is missing",
            change(NATURAL, &format!(",{{\"variables\"{second}"), "]}}"),
            "CoverageIssue",
            "Missing cases: add (suc",
        ),
        (
            "a universe is in itself",
            lines(&[
                r#"{"function":{"name":"T.t","type":"z S ","clauses":[{"variables":[],"patterns":"","kinds":"","result":"z S "}]}}"#,
            ]),
            "UnequalTypes",
            "are not equal",
        ),
    ] {
        let report = check(&load(&text), agda);
        let said = words(&report.diagnostics.join(" "));
        assert_eq!(report.outcome, Outcome::Rejected, "{what}: {said}");
        assert!(said.contains(&format!("error: [{tag}]")), "{what}: {said}");
        assert!(said.contains(expected), "{what}: {said}");
        assert!(report.certificate.is_none());
    }
}

/// The settings of the original source are not stored, so what they allow is not either.
#[test]
fn unsafe_settings_do_not_survive() {
    let Some(agda) = agda() else { return };
    for (text, expected) in [
        // This is the rule K, which `--without-K` does not have.
        (
            "open import Agda.Builtin.Equality
f : ∀ {a} {A : Set a} (x : A) (p : x ≡ x) → p ≡ refl
f x refl = refl",
            "SplitError.UnificationStuck",
        ),
        (
            "open import Agda.Builtin.Equality
data N : Set where
  zero : N
  suc : N → N
{-# TERMINATING #-}
f : (n : N) → n ≡ suc n
f n = f n",
            "TerminationIssue",
        ),
        (
            "data B : Set where
  yes no : B
{-# NON_COVERING #-}
f : B → B
f yes = no",
            "CoverageIssue",
        ),
    ] {
        let environment = load(&export("T", &format!("module T where\n{text}\n"), &["f"]).unwrap());
        let report = check(&environment, agda);
        let said = words(&report.diagnostics.join(" "));
        assert_eq!(report.outcome, Outcome::Rejected, "{expected}: {said}");
        assert!(said.contains(expected), "{expected}: {said}");
    }
}

/// The source is only a way to get the terms to Agda. If something else comes out of
/// it, even something that is right, then this is not an answer.
#[test]
fn only_what_was_stored_counts() {
    let Some(agda) = agda() else { return };
    let good = source(&load(TRANSPORT));
    let verdict = |source: Source| agda.check(&Job::for_source(source, &[], TIMEOUT), 1);
    let with = |text: String| Source { text, ..good.clone() };
    assert_eq!(verdict(good.clone()), Verdict::Accepted);

    // What the others need is always looked at as well.
    let mut only_last = good.clone();
    only_last.declarations = good.declarations[2..].to_vec();
    let postulate = "postulate more : Agda.Primitive.Level\n";
    // Agda finds out itself that this has to be the same value.
    let other = change(&good.text, " .(x) (", " x (");
    let changed = change(
        &good.text,
        " u = u\n",
        " u = (transport {a} {b} A F x x (Agda.Builtin.Equality._≡_.refl {a} {A} {x}) u)\n",
    );
    let hidden = good.text.replace("{-# OPTIONS --safe", "{-# OPTIONS");
    for (source, expected) in [
        (only_last, "read as something else: `Agda.Builtin.Equality._≡_`, `Transport.transport`"),
        (with(good.text.clone() + postulate), "SafeFlagPostulate"),
        (with(hidden.clone() + postulate + "f : Agda.Primitive.Level\nf = more\n"), "accepted"),
        (with(other), "accepted"),
        (with(changed), "TerminationIssue"),
        (with(good.text.clone() + "f : {-\n"), "ParseError"),
        (with(good.text.clone() + "open import Data.Nat\n"), "FileNotFound"),
    ] {
        match verdict(source) {
            Verdict::Inconclusive(message) | Verdict::Rejected(message) => {
                assert!(message.contains(expected), "{expected}: {message}");
            }
            Verdict::Accepted => assert_eq!(expected, "accepted"),
        }
    }
}

/// What the profile does not cover never gets into an export.
#[test]
fn everything_else_is_refused() {
    if agda().is_none() {
        return;
    }
    let data = "data N : Set where\n  zero : N\n  suc : N → N\n";
    let cases = [
        ("postulate f : Set", "it is a postulate, or abstract"),
        ("abstract\n  f : Set₁\n  f = Set", "it is a postulate, or abstract"),
        ("record f : Set where", "records are not supported"),
        ("data f {A : Set} : Set where c : A → f {A}", "hidden parameters"),
        ("data f : Set → Set₁ where c : (A : Set) → f A", "data types with indices"),
        ("data f : Set₁ where c : f", "in another universe than Set"),
        ("data f : Set where c : (N → f) → f", "something else than plain data"),
        ("f : Set → Set\nf A = {x : A} → {{y : A}} → A", "instance arguments"),
        ("f : (A : Set) → .A → Set\nf A _ = A", "irrelevance"),
        ("f : (@0 A : Set) → Set₁\nf A = Set", "erasure"),
        ("f : N → N\nf = λ { zero → zero ; (suc n) → n }", "functions with patterns in terms"),
        ("data E : Set where\nf : E → N\nf ()", "absurd patterns"),
        ("open import Agda.Builtin.Nat using (Nat)\nf : Nat\nf = 3", "literals"),
        ("open import Agda.Builtin.String\nf : String\nf = \"x\"", "it is a postulate"),
        ("open import Agda.Primitive\nf : Setω\nf = ∀ a → Set a", "Setω is not supported"),
        ("{-# OPTIONS --prop #-}", "[InfectiveImport]"),
        (
            "g : N → N\nf : N → N\nf zero = zero\nf (suc n) = g n\ng zero = zero\ng (suc n) = f n",
            "mutual definitions",
        ),
        ("f : N → N\nf n with n\n... | zero = n\n... | suc m = m", "`with` is not supported"),
        (
            "open import Agda.Primitive\nf : Level → Level\nf = lsuc",
            "a function on levels is used without arguments",
        ),
        (
            "record R : Set₁ where\n  field A : Set\nopen R\nf : R\nA f = N",
            "records are not supported",
        ),
    ];
    // Several run at a time, because each takes a while.
    std::thread::scope(|scope| {
        for cases in cases.chunks(cases.len().div_ceil(4)) {
            scope.spawn(move || {
                for (text, expected) in cases {
                    let text = match text.starts_with("{-#") {
                        true => format!("{text}\nmodule T where\nf : Set₁\nf = Prop\n"),
                        false => format!("module T where\n{data}{text}\n"),
                    };
                    let error = export("T", &text, &["f"]).expect_err(&text);
                    assert!(error.contains(expected), "{text}: {error}");
                }
            });
        }
    });
}

/// The type alias remains a declaration. Both the patterns and the application
/// must get their visibility from it, even through a second alias.
#[test]
fn hidden_arguments_through_an_alias() {
    let Some(agda) = agda() else { return };
    let program = "{-# OPTIONS --safe --without-K #-}
module Alias where
data N : Set where
  zero : N
Fun : Set₁
Fun = {A : Set} → A → A
Other : Set₁
Other = Fun
with-default : Other
with-default {A} x = x
with-2nd : N
with-2nd = with-default zero
sample : N
sample = with-2nd
";
    let exported = export("Alias", program, &["sample"]).unwrap();
    let environment = load(&exported);
    let text = source(&environment).text;
    assert!(text.contains("with-default : Other"), "{text}");
    assert!(text.contains("with-default {A}"), "{text}");
    assert!(text.contains("with-default {N}"), "{text}");
    assert!(text.contains("with-2nd : N"), "{text}");
    let report = check(&environment, agda);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
}

/// The nodes are general enough for other proofs.
#[test]
fn other_proofs_also_work() {
    let Some(agda) = agda() else { return };
    let text = "
module Several where
open import Agda.Primitive
open import Agda.Builtin.Equality

J : ∀ {a p} {A : Set a} (x : A) (P : (y : A) → x ≡ y → Set p) → P x refl → ∀ y e → P y e
J x P d .x refl = d

sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl e = e

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

eta : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) → (λ x → f x) ≡ f
eta f = refl

hidden : ∀ {a} (A : Set a) → ({x : A} → A) → Set a
hidden A f = A

use-hidden : ∀ {a} (A : Set a) → Set a
use-hidden A = hidden A (λ {x} → x)

large : ∀ a b → Set (lsuc (lsuc a ⊔ b))
large a b = Set (lsuc a ⊔ b)

data Bool : Set where
  true false : Bool

data Tree : Set where
  leaf : Bool → Tree
  node : Tree → Bool → Tree → Tree

mirror : Tree → Tree
mirror (leaf b)     = leaf b
mirror (node l b r) = node (mirror r) b (mirror l)

node-equal : ∀ {l l' r r'} b → l ≡ l' → r ≡ r' → node l b r ≡ node l' b r'
node-equal b refl refl = refl

mirror-mirror : ∀ t → mirror (mirror t) ≡ t
mirror-mirror (leaf b)     = refl
mirror-mirror (node l b r) = node-equal b (mirror-mirror l) (mirror-mirror r)

-- Nested recursive calls.
data N : Set where
  zero : N
  suc  : N → N

add mul : N → N → N
add zero    m = m
add (suc n) m = suc (add n m)
mul zero    m = zero
mul (suc n) m = add m (mul n m)

ackermann : N → N → N
ackermann zero    m       = suc m
ackermann (suc n) zero    = ackermann n (suc zero)
ackermann (suc n) (suc m) = ackermann n (ackermann (suc n) m)

-- The second pattern decides how many arguments there are.
xor : Bool → Bool → Bool
xor true true  = false
xor true false = true
xor false      = λ x → x
";
    let names = [
        "J",
        "sym",
        "trans",
        "cong",
        "eta",
        "use-hidden",
        "large",
        "mirror-mirror",
        "mul",
        "ackermann",
        "xor",
    ];
    let environment = load(&export("Several", text, &names).unwrap());
    let report = check(&environment, agda);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
}

/// Accepts everything, as if it was Agda.
struct Fake(&'static AtomicUsize);

impl Backend for Fake {
    fn id(&self) -> &str {
        "agda"
    }
    fn version(&self) -> &str {
        "2.9.0"
    }
    fn capabilities(&self) -> Capabilities {
        Capabilities::default()
    }
    fn check(&self, _: &Job<'_>, _: u32) -> Verdict {
        self.0.fetch_add(1, Ordering::Relaxed);
        Verdict::Accepted
    }
}

/// The audit refuses these, so that no program is started for them.
#[test]
fn the_audit_comes_first() {
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    assert_eq!(check(&load(TRANSPORT), &Fake(&CALLS)).outcome, Outcome::Accepted);
    assert_eq!(check(&load(NATURAL), &Fake(&CALLS)).outcome, Outcome::Accepted);
    assert_eq!(CALLS.load(Ordering::Relaxed), 2);
    let malformed = "does not have the form that the theory requires";
    let other = "`Agda.Builtin.Equality._≡_` is built into checkers but is not the standard one";
    let unknown = "the inductive type `T.D` is not supported";
    let data = |ty: &str, ctor: &str| {
        lines(&[&format!(
            r#"{{"data":{{"name":"T.D","type":"{ty}","params":0,"constructors":[{{"name":"T.D.c","type":"{ctor}"}}]}}}}"#
        )])
    };
    let function = |clause: &str| {
        lines(&[&format!(
            r#"{{"function":{{"name":"T.f","type":"U U p _ ","clauses":[{{"variables":[{{"name":"l","hidden":false,"type":"U "}}],{clause}}}]}}}}"#
        )])
    };
    assert_eq!(
        check(&load(&data("z S ", "c T.D c T.D p _ ")), &Fake(&CALLS)).outcome,
        Outcome::Accepted
    );
    let good = function(r#""patterns":"v 0 ","kinds":"v","result":"v 0 ""#);
    assert_eq!(check(&load(&good), &Fake(&CALLS)).outcome, Outcome::Accepted);
    for (text, expected) in [
        (change(TRANSPORT, r#""params":3"#, r#""params":2"#), other),
        (
            change(TRANSPORT, "v 1 A v 0 a v 0 a P x P A", "v 1 A v 0 a v 0 a p x P A"),
            "whether an argument is hidden is not clear",
        ),
        (change(TRANSPORT, "v 1 v 3 S p _ p x P A P a", "v 1 z S p _ p x P A P a"), other),
        // `c : (D → D) → D`, from which everything follows.
        (data("z S ", "c T.D c T.D p _ c T.D p _ "), unknown),
        // `c : Set → D` is in a larger universe, and `D : Set₁` is not plain.
        (data("z S ", "z S c T.D p _ "), unknown),
        (data("z s S ", "c T.D "), unknown),
        // This makes no value of `D`.
        (data("z S ", "c T.D z S p _ "), unknown),
        // A variable has to be bound by one pattern.
        (function(r#""patterns":"v 0 v 0 ","kinds":"vv","result":"v 0 ""#), malformed),
        (function(r#""patterns":"v 0 d ","kinds":"v","result":"v 0 ""#), malformed),
        (function(r#""patterns":"","kinds":"","result":"v 0 ""#), malformed),
        // Terms and patterns are different things.
        (function(r#""patterns":"v 0 ","kinds":"v","result":"v 0 d ""#), malformed),
        (function(r#""patterns":"v 0 s ","kinds":"v","result":"v 0 ""#), malformed),
        // Its type would depend on itself.
        (
            change(&good, r#""type":"U U p _ ""#, r#""type":"c T.f U p _ ""#),
            "`T.f` is not declared yet",
        ),
    ] {
        let mut environment = Environment::new(Manifest::agda(), LoadOptions::default());
        let said = match environment.load_prover_export(text.as_bytes()) {
            Ok(_) => {
                let report = check(&environment, &Fake(&CALLS));
                match report.outcome {
                    Outcome::Accepted => "accepted".into(),
                    Outcome::Refused => report.diagnostics.join("\n"),
                    outcome => panic!("{outcome:?}"),
                }
            }
            Err(error) => error.to_string(),
        };
        assert!(said.contains(expected), "{expected}: {said}");
    }
    assert_eq!(CALLS.load(Ordering::Relaxed), 4);
}
