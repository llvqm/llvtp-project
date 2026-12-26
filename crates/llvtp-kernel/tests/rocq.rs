//! Proofs from Rocq. Those tests that need Rocq 9.3.1 do nothing if it is not there,
//! unless `LLVTP_REQUIRE_ROCQ` is set. `ROCQ_PREFIX` says where it is.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use llvtp_ir::{
    Decl, Expr, Head, LevelId, Limits, ModuleBuilder, ModuleDigests, Name, NameId, encode,
};
use llvtp_kernel::{
    Backend, Capabilities, CheckOptions, Environment, Job, LoadOptions, Outcome, Report, Rocq,
    Verdict,
};
use llvtp_theory::Manifest;
use llvtp4rocq::{EmitSource, Emitter, Source};

const TRANSPORT: &str = include_str!("../../../tests/fixtures/rocq/transport.ndjson");
const NATURAL: &str = include_str!("../../../tests/fixtures/rocq/natural.ndjson");
const TIMEOUT: Duration = Duration::from_secs(120);

fn prefix() -> PathBuf {
    std::env::var_os("ROCQ_PREFIX")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::env::home_dir().unwrap_or_default().join(".opam/llvtp-rocq-9.3.1"))
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

/// Rocq with an exporter that was built from what is in `rocq/` now.
fn rocq() -> Option<&'static Rocq> {
    static ROCQ: OnceLock<Option<Rocq>> = OnceLock::new();
    let start = || {
        let prefix = prefix();
        if !prefix.join("bin/rocq").exists() && std::env::var_os("LLVTP_REQUIRE_ROCQ").is_none() {
            eprintln!("NOT RUN: {} has no Rocq", prefix.display());
            return None;
        }
        let built = Command::new(root().join("scripts/rocq_exporter.sh")).output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        Some(Rocq::new(&prefix, &root().join("target/rocq-exporter")).unwrap())
    };
    ROCQ.get_or_init(start).as_ref()
}

fn load(text: &str) -> Environment {
    let mut environment = Environment::new(Manifest::rocq(), LoadOptions::default());
    environment.load_prover_export(text.as_bytes()).unwrap();
    environment
}

/// Changes a text that is there exactly once.
fn change(old: &str, new: &str) -> String {
    change_in(TRANSPORT, old, new)
}

fn change_in(text: &str, old: &str, new: &str) -> String {
    assert_eq!(text.matches(old).count(), 1, "{old}");
    text.replace(old, new)
}

fn check(environment: &Environment, backend: &dyn Backend) -> Report {
    environment.check(&[backend], &CheckOptions::default()).unwrap()
}

/// Exports a source file with the script for users.
fn export(name: &str, text: &str) -> Result<String, String> {
    let temp = llvtp4lean::TempDir::new().unwrap();
    let dir = temp.path().canonicalize().unwrap();
    let [source, output] = [format!("{name}.v"), "out.ndjson".into()].map(|file| dir.join(file));
    std::fs::write(&source, text).unwrap();
    let mut command = Command::new(root().join("scripts/rocq_export.sh"));
    // Exercise a relative prefix from outside the project. The script changes
    // directories to run the prover and must keep the same installation.
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(prefix().canonicalize().unwrap(), dir.join("tools")).unwrap();
        command.current_dir(&dir).env("ROCQ_PREFIX", "./tools");
    }
    let ran = command.arg(&output).arg(&source).output().unwrap();
    if ran.status.success() {
        Ok(std::fs::read_to_string(&output).unwrap())
    } else {
        assert!(!output.exists());
        let words = String::from_utf8_lossy(&ran.stderr).into_owned();
        Err(words.split_whitespace().collect::<Vec<_>>().join(" "))
    }
}

/// The goal: what Rocq made is stored, and Rocq accepts it again with nothing else.
#[test]
fn transport_survives_the_round_trip() {
    let original = include_str!("../../../tests/fixtures/rocq/Transport.v");
    let Some(again) = survives("Transport", original, TRANSPORT) else { return };
    // The names of variables come back as well, which the check does not require.
    assert!(again == TRANSPORT, "{again}");
}

/// The same with a recursive type, a recursive function and a proof by induction.
#[test]
fn addition_survives_the_round_trip() {
    let original = include_str!("../../../tests/fixtures/rocq/Natural.v");
    survives("Natural", original, NATURAL);
}

#[test]
fn lists_survive_the_round_trip() {
    let original = include_str!("../../../tests/fixtures/rocq/Lists.v");
    let fixture = include_str!("../../../tests/fixtures/rocq/lists.ndjson");
    survives("Lists", original, fixture);
}

/// Constructors keep the two parameters in order, including in a field
/// of an earlier type. A function can still swap them in its result.
#[test]
fn two_parameters_survive_rechecking() {
    let Some(rocq) = rocq() else { return };
    let text = "
Inductive Pair (A B : Set) : Set :=
| pair : A -> B -> Pair A B.

Inductive Pairs (A B : Set) : Set :=
| empty : Pairs A B
| more : Pair A B -> Pairs A B -> Pairs A B.

Definition swap (A B : Set) (p : Pair A B) : Pair B A :=
  match p with pair _ _ a b => pair B A b a end.

Fixpoint flip (A B : Set) (xs : Pairs A B) : Pairs B A :=
  match xs with
  | empty _ _ => empty B A
  | more _ _ x rest => more B A (swap A B x) (flip A B rest)
  end.
";
    let environment = load(&export("Pairing", text).unwrap());
    let report = check(&environment, rocq);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
}

/// Returns the export of the source that was made from what is stored.
fn survives(name: &str, original: &str, fixture: &str) -> Option<String> {
    let rocq = rocq()?;
    let exported = export(name, original).unwrap();
    assert!(exported == fixture, "the fixture is not what Rocq makes of its source: {exported}");

    // Only the container goes on.
    let mut stored = Vec::new();
    load(&exported).write_containers(&mut stored).unwrap();
    let mut environment = Environment::new(Manifest::rocq(), LoadOptions::default());
    environment.load_containers(&stored[..]).unwrap();
    let report = check(&environment, rocq);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
    assert!(report.certificate.is_some());
    assert!(report.audit.unwrap().axioms.is_empty());

    let source = source(&environment).text;
    let again = export(name, &source).unwrap();
    assert_eq!(self::source(&load(&again)).text, source);
    Some(again)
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

/// Each of these is rejected for the reason that it was made for.
#[test]
fn rocq_rejects_what_was_changed() {
    let Some(rocq) = rocq() else { return };
    let result = r#"{"ie":34,"app":{"fn":33,"arg":2}}"#;
    for (what, text, expected) in [
        (
            "the match has the type `F x`, without the index",
            change(result, r#"{"ie":34,"app":{"fn":33,"arg":30}}"#),
            r#""match e with | Logic.eq_refl => u end" has type "F x" while it is expected to have type "F y""#,
        ),
        (
            "the match has the type `F y` with the outer `y`",
            change(result, r#"{"ie":34,"app":{"fn":33,"arg":22}}"#),
            r#""u" has type "F x" while it is expected to have type "F y""#,
        ),
        // `transport` itself is still right, but its theorem needs to unfold it.
        (
            "transport is opaque",
            change(r#""value":41,"opaque":false"#, r#""value":41,"opaque":true"#),
            r#"to have type "Logic.eq (transport A F x x Logic.eq_refl u) u""#,
        ),
        (
            "a constraint is missing",
            change(r#",[9,"<=",5]"#, ""),
            "Universe constraints are not implied by the ones declared: u1 <= transport.u1",
        ),
        (
            "the theorem is about `x` instead of `u`",
            change(r#"{"ie":59,"app":{"fn":58,"arg":1}}"#, r#"{"ie":59,"app":{"fn":58,"arg":2}}"#),
            r#""x" has type "A" while it is expected to have type "F x""#,
        ),
        (
            "the argument of the recursive call does not get smaller",
            change_in(NATURAL, r#""body":44},"struct":0"#, r#""body":44},"struct":1"#),
            r#"Recursive call to f_0_ has principal argument equal to "m" instead of a subterm"#,
        ),
        // `add (suc n) m` is `add n m`. The function is right, but not the theorem.
        (
            "a branch is another one",
            change_in(NATURAL, r#"{"binders":1,"body":41}"#, r#"{"binders":1,"body":40}"#),
            r#"while it is expected to have type "Logic.eq (add (suc n0) zero) (suc n0)""#,
        ),
    ] {
        let report = check(&load(&text), rocq);
        let said = report.diagnostics.join(" ");
        let words = said.split_whitespace().collect::<Vec<_>>().join(" ");
        assert_eq!(report.outcome, Outcome::Rejected, "{what}: {words}");
        assert!(words.contains(expected), "{what}: {words}");
        assert!(report.certificate.is_none());
    }
}

/// The source is only a way to get the terms to Rocq. If something else comes out of
/// it, even something that is right, then this is not an answer.
#[test]
fn only_what_was_stored_counts() {
    let Some(rocq) = rocq() else { return };
    let good = source(&load(TRANSPORT));
    let verdict = |source: Source| rocq.check(&Job::for_source(source, &[], TIMEOUT), 1);
    let with = |text: String| Source { text, ..good.clone() };
    assert_eq!(verdict(good.clone()), Verdict::Accepted);

    let more = "Definition more@{u} (A : Type@{u}) (x : A) : A := x.\n";
    let axiom = "Axiom more : forall A : Prop, A.\n";
    let mut fewer = good.clone();
    fewer.declarations.pop();
    let opaque = good.text.replace("Theorem", "Definition").replace(".\nProof\n", " :=\n");
    for (source, expected) in [
        (with(good.text.clone() + more), "read as something else: `Transport.more`"),
        (with(good.text.clone() + axiom), "rocqchk does not agree"),
        (fewer, "read as something else: `Transport.transport_refl`"),
        (with(opaque), "read as something else: `Transport.transport_refl`"),
        (with(good.text.clone() + "Definition :=.\n"), "Syntax error"),
        (with(good.text.clone() + "From Stdlib Require Import List.\n"), "Cannot find"),
    ] {
        match verdict(source) {
            Verdict::Inconclusive(message) => {
                assert!(message.contains(expected), "{expected}: {message}");
            }
            other => panic!("{expected}: {other:?}"),
        }
    }
}

/// What the profile does not cover never gets into an export.
#[test]
fn everything_else_is_refused() {
    if rocq().is_none() {
        return;
    }
    let cases = [
        ("Definition f (A : Type) (l : list A) : list A := l.", "recursive types other than"),
        (
            "Unset Elimination Schemes. Inductive t : Set := c : (nat -> t) -> t.",
            "recursive types other than plain data",
        ),
        (
            "Fixpoint f (n : nat) := match n with O => O | S m => g m end
             with g (n : nat) := match n with O => O | S m => f m end.",
            "mutual fixpoints",
        ),
        ("CoFixpoint f (A : Prop) : A := f A.", "ill-formed"),
        ("Axiom a : forall A : Type, A.", "T.a is an axiom"),
        ("Definition f (A : Type) (x : A) : A := let y := x in y.", "local definitions"),
        ("Definition f (A : Type) (x : A) : A := (x : A).", "casts"),
        ("Polymorphic Definition f@{u} (A : Type@{u}) (x : A) : A := x.", "universe polymorphic"),
        ("Definition f (A : SProp) (x : A) : A := x.", "SProp"),
        ("Module M. Definition f (A : Type) (x : A) : A := x. End M.", "modules in a file"),
        ("Unset Universe Checking. Definition f : Type := Type.", "without the usual checks"),
        ("Unset Guard Checking. Definition f : Type := Prop.", "without the usual checks"),
        ("Universe v. Definition f (A : Type@{v}) (x : A) : A := x.", "not from a declaration"),
        ("Definition é (A : Type) (x : A) : A := x.", "not ASCII"),
        ("Unset Elimination Schemes. Record r (A : Type) : Type := { x : A }.", "records"),
        (
            "Unset Elimination Schemes. Inductive a : Prop := x with b : Prop := y.",
            "mutual inductive types",
        ),
        (
            "Set Primitive Projections. Unset Elimination Schemes. \
             CoInductive s : Prop := { h : s }.",
            "coinductive types",
        ),
    ];
    for (text, expected) in cases {
        let error = export("T", text).expect_err(text);
        assert!(error.contains(expected), "{text}: {error}");
    }
}

/// The nodes are general enough for other proofs about equality.
#[test]
fn other_proofs_about_equality_also_work() {
    let Some(rocq) = rocq() else { return };
    let text = "
Definition J (A : Type) (x : A) (P : forall y : A, x = y -> Type) (d : P x eq_refl)
    (y : A) (e : x = y) : P y e :=
  match e as e' in _ = y' return P y' e' with eq_refl => d end.
Definition sym (A : Type) (x y : A) (e : x = y) : y = x :=
  match e with eq_refl => eq_refl end.
Theorem sym_sym (A : Type) (x y : A) (e : x = y) : sym A y x (sym A x y e) = e.
Proof. destruct e. reflexivity. Qed.
Theorem ap (A B : Type) (f : A -> B) (x y : A) (e : x = y) : f x = f y.
Proof. rewrite e. reflexivity. Qed.
Theorem from_the_library (A : Type) (x y : A) (e : x = y) : y = x.
Proof. exact (eq_sym e). Qed.
Definition needs_a_universe_above_set : Type := Prop.
Monomorphic Definition named@{a b | a < b} (A : Type@{b}) : Type@{b} := Type@{a}.
";
    let environment = load(&export("Equality", text).unwrap());
    let report = check(&environment, rocq);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
}

/// Rocq's own data types are as good as others, and what it proves about them. The
/// schemes for `SProp` that it makes are left out with a message.
#[test]
fn other_proofs_by_induction_also_work() {
    let Some(rocq) = rocq() else { return };
    let text = "
Theorem add_0_r (n : nat) : n + 0 = n.
Proof.
  induction n as [| n h]. reflexivity.
  exact (match h in _ = x return S (n + 0) = S x with eq_refl => eq_refl end).
Qed.
Definition not (b : bool) : bool := match b with true => false | false => true end.
Theorem not_not (b : bool) : not (not b) = b.
Proof. destruct b; reflexivity. Qed.
Inductive tree : Set := leaf : bool -> tree | node : tree -> nat -> tree -> tree.
Fixpoint mirror (t : tree) : tree :=
  match t with leaf b => leaf b | node l n r => node (mirror r) n (mirror l) end.
Theorem mirror_mirror (t : tree) : mirror (mirror t) = t.
Proof.
  induction t as [b | l hl n r hr]. reflexivity.
  exact (match hl in _ = x return node (mirror (mirror l)) n (mirror (mirror r)) = node x n r with
         | eq_refl => match hr in _ = y return
             node (mirror (mirror l)) n (mirror (mirror r)) = node (mirror (mirror l)) n y with
             | eq_refl => eq_refl end end).
Qed.
(* The variable has the name of the type. *)
Fixpoint last (tree : tree) (n : nat) {struct tree} : bool :=
  match tree with leaf b => b | node _ _ r => last r n end.
";
    let environment = load(&export("Trees", text).unwrap());
    let report = check(&environment, rocq);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
}

/// Accepts everything, as if it was Rocq.
struct Fake(&'static AtomicUsize);

impl Backend for Fake {
    fn id(&self) -> &str {
        "rocq"
    }
    fn version(&self) -> &str {
        "9.3.1"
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
    assert_eq!(CALLS.load(Ordering::Relaxed), 1);
    let malformed = "does not have the form that the theory requires";
    let other = "`Corelib.Init.Logic.eq` is built into checkers but is not the standard one";
    for (old, new, expected) in [
        (r#""fields":0"#, r#""fields":1"#, other),
        (r#""indices":1"#, r#""indices":0"#, other),
        // `eq` for proofs of propositions only.
        (r#"{"ie":0,"sort":2}"#, r#"{"ie":0,"sort":0}"#, other),
        (
            r#"{"in":5,"str":{"pre":4,"str":"eq"}}"#,
            r#"{"in":5,"str":{"pre":4,"str":"eq2"}}"#,
            "the inductive type `Corelib.Init.Logic.eq2` is not supported",
        ),
        (r#"{"binders":2,"body":34}"#, r#"{"binders":0,"body":3}"#, malformed),
        // `transport` would be its own value, which has any type.
        (r#""value":41,"#, r#""value":42,"#, malformed),
    ] {
        let mut text = change(old, new);
        if new.contains("42") {
            // The next term is not yet there, so it can be put before the declaration.
            text = text.replace(
                "{\"def\":{\"name\":10",
                "{\"ie\":42,\"const\":{\"name\":10,\"us\":[3,5]}}\n{\"def\":{\"name\":10",
            );
            let end = text.find("{\"in\":17").unwrap();
            text.truncate(end);
            text += "{\"end\":{\"declarations\":2}}\n";
        }
        let report = check(&load(&text), &Fake(&CALLS));
        assert_eq!(report.outcome, Outcome::Refused, "{new}");
        let said = report.diagnostics.join("\n");
        assert!(said.contains(expected), "{expected}: {said}");
    }
    assert_eq!(CALLS.load(Ordering::Relaxed), 1);
}

/// Both a local fixpoint and a call to another recursive definition used to
/// be ruled out by the profile for Rocq 9.3.0.
#[test]
fn nested_fixpoints_survive_rechecking() {
    let Some(rocq) = rocq() else { return };
    let program = "
Fixpoint add (n m : nat) {struct n} : nat :=
  match n with O => m | S k => S (add k m) end.
Fixpoint mul (n m : nat) {struct n} : nat :=
  match n with O => O | S k => add m (mul k m) end.
Fixpoint copy (n : nat) : nat :=
  match n with O => O | S k =>
    S ((fix inner (j : nat) := match j with O => O | S i => S (inner i) end) (copy k))
  end.
Theorem twice : mul (S (S O)) (S O) = copy (S (S O)).
Proof. reflexivity. Qed.
";
    let export = export("Nested", program).unwrap();
    let report = check(&load(&export), rocq);
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
    assert!(report.certificate.is_some());
}

/// The call to Natural.add is a call to a fixpoint in another IR module.
/// Rocq 9.3.1 can check it just as it checks a call in the same module.
#[test]
fn a_fixpoint_can_call_one_in_an_earlier_module() {
    use llvtp_ir::{BinderInfo, ExtChild, Library};
    use llvtp_theory::rocq::{Constant, Fix, Match};

    let manifest = Manifest::rocq();
    let limits = Limits::default();
    let base = llvtp4rocq::import(&manifest, &limits, NATURAL.as_bytes()).unwrap();
    let digests = ModuleDigests::compute(&base, &limits).unwrap();
    let mut library = Library::new();
    let first = library.link(&base, &digests, &limits).unwrap();
    let index = base.name_index();
    let mut b = ModuleBuilder::new(limits);
    let name = |b: &mut ModuleBuilder, path: &str| {
        path.split('.').fold(NameId::ANONYMOUS, |parent, part| {
            let part = b.string(part).unwrap();
            b.name(Name::Str(parent, part)).unwrap()
        })
    };
    let levels = b.levels(&[]).unwrap();
    let [ty, zero, add] = ["Natural.N", "Natural.zero", "Natural.add"].map(|path| {
        let id = first.offset(index.find(path).unwrap());
        let name = name(&mut b, path);
        b.import(name, library.key(id)).unwrap();
        b.expr(Expr::Const(name, levels)).unwrap()
    });
    // sum n = match n with zero => zero | suc p => add p (sum p) end.
    let sum = name(&mut b, "Natural.sum");
    let (name, info) = (NameId::ANONYMOUS, BinderInfo::Default);
    let arrow = b.expr(Expr::Pi { name, info, ty, body: ty }).unwrap();
    let var = b.expr(Expr::BVar(0)).unwrap();
    let itself = b.expr(Expr::BVar(2)).unwrap();
    let call = b.expr(Expr::App(itself, var)).unwrap();
    let left = b.expr(Expr::App(add, var)).unwrap();
    let step = b.expr(Expr::App(left, call)).unwrap();
    let case = Match {
        ty,
        result: ExtChild { binders: 1, expr: ty },
        value: var,
        branches: vec![ExtChild { binders: 0, expr: zero }, ExtChild { binders: 1, expr: step }],
    };
    let body = b.ext(case.node()).unwrap();
    let body = b.expr(Expr::Lam { name, info, ty, body }).unwrap();
    let value = b.ext(Fix { ty: arrow, body, argument: 0 }.node()).unwrap();
    let head = Head { name: sum, level_params: Box::default(), ty: arrow };
    let constant = Constant { head, value, is_opaque: false, constraints: Vec::new() };
    let decl = constant.decl(&mut b).unwrap();
    b.add_decl(decl).unwrap();
    let next = b.finish(base.meta().clone());

    let mut environment = Environment::new(manifest, LoadOptions::default());
    environment.load_containers(&encode(&base)[..]).unwrap();
    environment.load_containers(&encode(&next)[..]).unwrap();
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let report = check(&environment, &Fake(&CALLS));
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
    assert_eq!(CALLS.load(Ordering::Relaxed), 1);
    if let Some(rocq) = rocq() {
        let report = check(&environment, rocq);
        assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
        assert!(report.certificate.is_some());
    }
}

/// Only plain data can be declared.
#[test]
fn other_types_are_refused() {
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let declare = |sort: &str, ctor: u32| {
        let lines = [
            r#"{"meta":{"format":{"name":"rocq-export","version":"1.0"},"rocq":{"version":"9.3.1","vo":90301}}}"#,
            r#"{"il":1,"succ":0}"#,
            sort,
            r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"D"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"c"}}"#,
            r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":2,"pi":{"name":0,"type":1,"body":1}}"#,
            r#"{"ie":3,"pi":{"name":0,"type":2,"body":1}}"#,
            r#"{"ie":4,"pi":{"name":0,"type":0,"body":1}}"#,
            r#"{"ie":5,"pi":{"name":0,"type":1,"body":0}}"#,
            &format!(
                r#"{{"inductive":{{"name":2,"universes":[],"type":0,"params":0,"indices":0,"constructors":[{{"name":3,"type":{ctor},"fields":1}}]}}}}"#
            ),
            r#"{"end":{"declarations":1}}"#,
        ];
        check(&load(&(lines.join("\n") + "\n")), &Fake(&CALLS))
    };
    let set = r#"{"ie":0,"sort":1}"#;
    assert_eq!(declare(set, 2).outcome, Outcome::Accepted);
    for (sort, ctor) in [
        // `c : (D -> D) -> D`, from which everything follows.
        (set, 3),
        // `c : Set -> D`, which is in a larger universe.
        (set, 4),
        // `c : D -> Set` is not a constructor of `D`.
        (set, 5),
        // Another number of arguments than it says.
        (set, 1),
        // `D : Prop`, for which matches have other rules.
        (r#"{"ie":0,"sort":0}"#, 2),
    ] {
        let report = declare(sort, ctor);
        assert_eq!(report.outcome, Outcome::Refused, "{ctor}");
        let said = report.diagnostics.join("\n");
        assert!(said.contains("the inductive type `T.D` is not supported"), "{said}");
    }
    assert_eq!(CALLS.load(Ordering::Relaxed), 1);
}

/// What only Lean has is not part of the theory.
#[test]
fn declarations_of_lean_are_refused() {
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let limits = Limits::default();
    let import = llvtp4rocq::import(&Manifest::rocq(), &limits, TRANSPORT.as_bytes());
    let mut builder = ModuleBuilder::new(limits);
    let name = builder.string("anything").unwrap();
    let name = builder.name(Name::Str(NameId::ANONYMOUS, name)).unwrap();
    let ty = builder.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let head = Head { name, level_params: Box::default(), ty };
    builder.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
    let module = builder.finish(import.unwrap().meta().clone());
    let mut environment = Environment::new(Manifest::rocq(), LoadOptions::default());
    environment.load_containers(&encode(&module)[..]).unwrap();
    let report = check(&environment, &Fake(&CALLS));
    assert_eq!(report.outcome, Outcome::Refused, "{:?}", report.diagnostics);
    assert_eq!(CALLS.load(Ordering::Relaxed), 0);
}
