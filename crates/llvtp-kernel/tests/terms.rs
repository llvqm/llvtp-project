//! Questions about single terms.

use std::path::Path;
use std::time::Duration;

use llvtp_ir::{ClosedTerm, IrError};
use llvtp_kernel::{
    CheckOptions, EnvError, Environment, LoadError, LoadOptions, Native, Outcome, Report, TermError,
};
use llvtp_theory::{AuditOptions, Manifest, PermittedAxiom, Revocation};
use llvtp4lean::{ImportError, emit_term};
use serde_json::Value;

const LONG: Duration = Duration::from_secs(100);

fn source(name: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    std::fs::read_to_string(dir.join(format!("{name}.ndjson"))).unwrap()
}

fn environment(text: &str) -> Environment {
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    environment.load_lean_export(text.as_bytes()).unwrap();
    environment
}

fn accept(environment: &Environment) -> Report {
    let report = environment.check(&[&Native], &CheckOptions::default()).unwrap();
    assert_eq!(report.outcome, Outcome::Accepted, "{:?}", report.diagnostics);
    report
}

/// An export without its declarations.
struct Terms {
    lines: Vec<String>,
}

impl Terms {
    fn of(export: &str) -> Self {
        let kept = export.lines().filter(|line| {
            let record: Value = serde_json::from_str(line).unwrap();
            ["meta", "in", "il", "ie"].iter().any(|key| record.get(key).is_some())
        });
        Self { lines: kept.map(str::to_owned).collect() }
    }

    /// The export up to a term, which makes this term the one that is meant.
    fn text(&self, id: u64) -> String {
        let last = format!("\"ie\":{id},");
        let end = format!("\"ie\":{id}}}");
        let at = self.lines.iter().position(|line| line.contains(&last) || line.ends_with(&end));
        self.lines[..=at.unwrap()].iter().map(|line| format!("{line}\n")).collect()
    }

    /// Adds a term and returns its number.
    fn add(&mut self, record: &str) -> u64 {
        let id = self.lines.iter().filter(|line| line.contains("\"ie\":")).count() as u64;
        self.lines.push(format!("{{\"ie\":{id},{record}}}"));
        id
    }

    fn name(&self, path: &str) -> u64 {
        let mut name = 0;
        for part in path.split('.') {
            name = (self.lines.iter())
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .find(|record| record["str"]["pre"] == name && record["str"]["str"] == *part)
                .and_then(|record| record["in"].as_u64())
                .unwrap();
        }
        name
    }
}

struct Declaration {
    is_theorem: bool,
    ty: u64,
    value: u64,
}

fn declarations(export: &str) -> Vec<Declaration> {
    (export.lines())
        .filter_map(|line| {
            let record: Value = serde_json::from_str(line).unwrap();
            let (is_theorem, decl) = match (record.get("thm"), record.get("def")) {
                (Some(decl), _) => (true, decl),
                (_, Some(decl)) => (false, decl),
                _ => return None,
            };
            let at = |key: &str| decl[key].as_u64().unwrap();
            Some(Declaration { is_theorem, ty: at("type"), value: at("value") })
        })
        .collect()
}

#[track_caller]
fn wrong<T: std::fmt::Debug>(result: Result<T, TermError>, expected: &str) {
    match result.unwrap_err() {
        TermError::Wrong(reason) => assert_eq!(reason, expected),
        other => panic!("{other:?}"),
    }
}

/// What the declarations of a library say must hold for their terms.
#[test]
fn declarations_can_be_asked_about() {
    for name in ["core-4.35.0", "core-4.37.0"] {
        let export = source(name);
        let (environment, terms) = (environment(&export), Terms::of(&export));
        let report = accept(&environment);
        let read = |id| environment.read_term(terms.text(id).as_bytes()).unwrap();
        let declarations = declarations(&export);
        assert!(declarations.len() > 50);
        let (mut before, mut different): (Option<ClosedTerm>, _) = (None, 0);
        for Declaration { is_theorem, ty, value } in declarations {
            let (ty, value) = (read(ty), read(value));
            let found = environment.check_type(&report, &value, LONG).unwrap();
            environment.check_defeq(&report, &found, &ty, LONG).unwrap();
            let proved = environment.check_proof(&report, &ty, &value, LONG);
            if is_theorem {
                proved.unwrap();
                if let Some(other) = before.replace(ty.clone()) {
                    // Some neighbours say the same in other words.
                    let same = environment.check_defeq(&report, &other, &ty, LONG).is_ok();
                    let proved = environment.check_proof(&report, &other, &value, LONG);
                    if same {
                        proved.unwrap();
                    } else {
                        wrong(proved, "the proof does not prove the statement");
                        different += 1;
                    }
                }
            } else if proved.is_err() {
                // Lean also defines proofs, for its own use.
                wrong(proved, "the statement is not a proposition");
            }
            // What was returned can be given again.
            let mut text = Vec::new();
            emit_term(&found, &mut text).unwrap();
            assert_eq!(environment.read_term(&text[..]).unwrap(), found);
        }
        assert!(different > 10, "{different}");
    }
}

/// Terms of ABI 1.0 are read and mean the same.
#[test]
fn abi_1_0_stays_readable() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/abi/1.0");
    let record = |name: &str| std::fs::read(dir.join(name)).unwrap();
    let mut environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    environment.load_containers(&record("core-4.37.0.llvtp")[..]).unwrap();
    let report = accept(&environment);
    let read = |name| environment.read_term(&record(name)[..]).unwrap();
    let (statement, proof) = (read("statement.ndjson"), read("proof.ndjson"));
    environment.check_proof(&report, &statement, &proof, LONG).unwrap();
    let found = environment.check_type(&report, &proof, LONG).unwrap();
    environment.check_defeq(&report, &found, &statement, LONG).unwrap();
    let swapped = environment.check_proof(&report, &proof, &statement, LONG);
    assert!(matches!(swapped, Err(TermError::Wrong(_))), "{swapped:?}");
}

#[test]
fn terms_are_judged_by_the_modules_revision() {
    // The proof of `accTheorem` depends on a rule that revision 3 lacks.
    let export = source("witness-acc-theorem");
    let theorem = declarations(&export).pop().unwrap();
    let label = |text: &str| {
        let core = source("core-4.37.0");
        text.replacen(text.lines().next().unwrap(), core.lines().next().unwrap(), 1)
    };
    let last = export.lines().rfind(|line| line.starts_with("{\"thm\"")).unwrap();
    let rest = export.replace(&format!("{last}\n"), "");
    for (export, holds) in [(rest.clone(), true), (label(&rest), false)] {
        let (environment, terms) = (environment(&export), Terms::of(&export));
        let report = accept(&environment);
        let read = |id| environment.read_term(terms.text(id).as_bytes()).unwrap();
        let (statement, proof) = (read(theorem.ty), read(theorem.value));
        let proved = environment.check_proof(&report, &statement, &proof, LONG);
        assert_eq!(proved.is_ok(), holds, "{proved:?}");
        if holds {
            // A term of the other revision is not looked at.
            let other = label(&terms.text(theorem.ty));
            let other = environment.read_term(other.as_bytes()).unwrap();
            let error = environment.check_type(&report, &other, LONG).unwrap_err();
            let TermError::Environment(EnvError::Load(LoadError::Ir(error))) = error else {
                panic!("{error:?}")
            };
            assert!(matches!(error, IrError::MixedTheories { .. }), "{error}");
        }
    }
}

#[test]
fn questions_need_an_accepting_report() {
    let export = source("core-4.37.0");
    let (environment, mut terms) = (environment(&export), Terms::of(&export));
    let report = accept(&environment);
    let nat = terms.name("Nat");
    let nat = terms.add(&format!("\"const\":{{\"name\":{nat},\"us\":[]}}"));
    let nat = environment.read_term(terms.text(nat).as_bytes()).unwrap();
    environment.check_type(&report, &nat, LONG).unwrap();
    let ask = |environment: &Environment, report| environment.check_type(report, &nat, LONG);
    let refused = |result| assert!(matches!(result, Err(TermError::NotAccepted)), "{result:?}");

    let nothing = Environment::new(Manifest::lean4(), LoadOptions::default());
    let error = ask(&nothing, &report).unwrap_err();
    assert!(matches!(error, TermError::Environment(EnvError::NothingLoaded)), "{error}");

    let audit = AuditOptions { axioms: Some(Vec::new()), required: Vec::new() };
    let options = CheckOptions { audit, ..CheckOptions::default() };
    let failed = environment.check(&[&Native], &options).unwrap();
    assert_eq!(failed.outcome, Outcome::Refused);
    refused(ask(&environment, &failed));

    // A report counts for the same declarations, wherever they are, and no longer
    // for a library that has grown.
    let start = &export[..export.find("{\"thm\"").unwrap()];
    let mut part = self::environment(start);
    refused(ask(&part, &report));
    let first = accept(&part);
    ask(&part, &first).unwrap();
    part.load_lean_export(export.as_bytes()).unwrap();
    refused(ask(&part, &first));
    ask(&part, &report).unwrap();

    // The checker has to be fit for the revision.
    let mut manifest = Manifest::lean4();
    manifest.revoked.push(Revocation {
        checker: "llvtp".into(),
        version: env!("CARGO_PKG_VERSION").into(),
        revision: 3,
        reason: "a test".into(),
    });
    let mut revoked = Environment::new(manifest, LoadOptions::default());
    revoked.load_lean_export(export.as_bytes()).unwrap();
    let error = ask(&revoked, &report).unwrap_err();
    let TermError::Unqualified { outcome: Outcome::Revoked, reason } = error else {
        panic!("{error:?}")
    };
    assert!(reason.contains("a test"), "{reason}");
}

#[test]
fn terms_rest_on_permitted_axioms_and_known_constants() {
    let export = source("core-4.37.0");
    let (environment, mut terms) = (environment(&export), Terms::of(&export));
    let mut constant = |path: &str, levels: &str| {
        let name = terms.name(path);
        let id = terms.add(&format!("\"const\":{{\"name\":{name},\"us\":[{levels}]}}"));
        environment.read_term(terms.text(id).as_bytes()).unwrap()
    };
    let sorry = constant("sorryAx", "0");
    let [propext, funext] = [constant("propext", ""), constant("funext", "1,1")];
    let names = terms.lines.iter().filter(|line| line.contains("\"in\":")).count() + 1;
    terms.lines.push(format!("{{\"in\":{names},\"str\":{{\"pre\":0,\"str\":\"unknown\"}}}}"));
    let unknown = terms.add(&format!("\"const\":{{\"name\":{names},\"us\":[]}}"));
    let unknown = environment.read_term(terms.text(unknown).as_bytes()).unwrap();

    let report = accept(&environment);
    let ask = |report, term| environment.check_type(report, term, LONG);
    let error = |report, term| ask(report, term).unwrap_err();
    // `sorryAx` is declared and unused, which the check did not mind.
    let found = error(&report, &sorry);
    assert!(matches!(found, TermError::Axiom { .. }), "{found:?}");
    assert_eq!(found.to_string(), "`sorryAx` is not a permitted axiom");
    ask(&report, &propext).unwrap();
    ask(&report, &funext).unwrap();
    let found = error(&report, &unknown);
    assert!(matches!(found, TermError::UnknownConstant { .. }), "{found:?}");
    assert_eq!(found.to_string(), "`unknown` is not declared");

    // The report of a check that permitted it.
    let permitted = ["sorryAx", "propext", "Quot.sound", "Classical.choice"];
    let permitted = permitted.map(|name| PermittedAxiom { name: name.into(), digest: None });
    let audit = AuditOptions { axioms: Some(permitted.into()), required: Vec::new() };
    let options = CheckOptions { audit, ..CheckOptions::default() };
    let relaxed = environment.check(&[&Native], &options).unwrap();
    ask(&relaxed, &sorry).unwrap();
}

#[test]
fn wrong_terms_are_rejected() {
    let export = source("rules-4.37.0");
    let environment = environment(&export);
    let report = accept(&environment);
    let mut terms = Terms::of(&export);
    let constant = |terms: &mut Terms, path: &str| {
        let name = terms.name(path);
        terms.add(&format!("\"const\":{{\"name\":{name},\"us\":[]}}"))
    };
    let app = |terms: &mut Terms, function: u64, argument: u64| {
        terms.add(&format!("\"app\":{{\"arg\":{argument},\"fn\":{function}}}"))
    };
    let nat = constant(&mut terms, "Nat");
    let succ = constant(&mut terms, "Nat.succ");
    let truth = constant(&mut terms, "Rules.Truth");
    let intro = constant(&mut terms, "Rules.Truth.intro");
    let [four, five] = [4, 5].map(|value| terms.add(&format!("\"natVal\":\"{value}\"")));
    let next = app(&mut terms, succ, four);
    let applied = app(&mut terms, four, five);
    let mismatch = app(&mut terms, succ, intro);
    let variable = terms.add("\"bvar\":0");

    let read = |id| environment.read_term(terms.text(id).as_bytes());
    let read_ok = |id| read(id).unwrap();
    let equal = |a, b| environment.check_defeq(&report, &read_ok(a), &read_ok(b), LONG);
    let prove = |a, b| environment.check_proof(&report, &read_ok(a), &read_ok(b), LONG);
    let type_of = |id| environment.check_type(&report, &read_ok(id), LONG);
    equal(next, five).unwrap();
    wrong(equal(next, four), "the terms are not equal");
    wrong(equal(four, nat), "the terms have different types");
    prove(truth, intro).unwrap();
    wrong(prove(truth, five), "the proof does not prove the statement");
    wrong(prove(nat, five), "the statement is not a proposition");
    wrong(prove(five, five), "a type is expected");
    let found = type_of(next).unwrap();
    environment.check_defeq(&report, &found, &read_ok(nat), LONG).unwrap();
    wrong(type_of(applied), "something that is not a function has an argument");
    assert!(matches!(type_of(mismatch), Err(TermError::Wrong(_))));

    let error = read(variable).unwrap_err();
    assert!(error.to_string().contains("unbound variable"), "{error}");
}

#[test]
fn hard_questions_end_in_time() {
    let export = source("rules-4.37.0");
    let environment = environment(&export);
    let report = accept(&environment);
    // `literal_rec` with a recursion that is a million steps deep.
    let terms = Terms::of(&export);
    let name = terms.name("Rules.literal_rec");
    let theorem = export.lines().find(|line| line.contains(&format!("\"name\":{name},\"type\"")));
    let theorem: Value = serde_json::from_str(theorem.unwrap()).unwrap();
    let hard = |field: &str| {
        let text = terms.text(theorem["thm"][field].as_u64().unwrap());
        let text = text.replace("\"natVal\":\"5\"", "\"natVal\":\"1000000\"");
        let text = text.replace("\"natVal\":\"10\"", "\"natVal\":\"2000001\"");
        environment.read_term(text.as_bytes()).unwrap()
    };
    let (statement, proof) = (hard("type"), hard("value"));
    let error = environment.check_proof(&report, &statement, &proof, Duration::from_millis(50));
    assert!(matches!(error, Err(TermError::Unfinished(_))), "{error:?}");
}

#[test]
fn memory_for_questions_is_limited() {
    let export = source("rules-4.37.0");
    // Small modules need little memory one at a time.
    let mut options = LoadOptions { module_terms: 500, ..LoadOptions::default() };
    let report = accept(&environment(&export));
    let mut found = Vec::new();
    for kilobytes in [1000, 1400, 2000, 2800, 4000, 5600, 8000] {
        options.limits.memory = kilobytes << 10;
        let mut environment = Environment::new(Manifest::lean4(), options.clone());
        if environment.load_lean_export(export.as_bytes()).is_err() {
            continue;
        }
        let text = format!("{}\n{{\"ie\":0,\"sort\":0}}\n", export.lines().next().unwrap());
        let term = environment.read_term(text.as_bytes()).unwrap();
        match environment.check_type(&report, &term, LONG) {
            Ok(_) => found.push(true),
            Err(TermError::Environment(EnvError::Load(LoadError::Ir(IrError::Limit {
                what: "memory",
                ..
            })))) => found.push(false),
            Err(error) => panic!("{error:?}"),
        }
    }
    assert!(found.starts_with(&[false]) && found.ends_with(&[true]), "{found:?}");
}

#[test]
fn malformed_terms_are_refused() {
    let export = source("core-4.37.0");
    let environment = Environment::new(Manifest::lean4(), LoadOptions::default());
    let read = |text: &str| -> ImportError { environment.read_term(text.as_bytes()).unwrap_err() };
    let meta = export.lines().next().unwrap();
    for (text, line, reason) in [
        (String::new(), 1, "empty"),
        (format!("{meta}\n"), 2, "there is no term"),
        ("{\"ie\":0,\"sort\":0}\n".to_owned(), 1, "metadata"),
        (format!("{meta}\n{{\"ie\":0,\"sort\":0}}"), 2, "incomplete"),
        (format!("{meta}\n{{\"ie\":1,\"sort\":0}}\n"), 2, "identifier 1"),
        (format!("{meta}\n{{\"ie\":0,\"sort\":1}}\n"), 2, "identifier 1"),
        (format!("{meta}\n{meta}\n"), 2, "unexpected metadata"),
        (format!("{meta}\n{{\"bvar\":0,\"ie\":0}}\n"), 3, "unbound variable"),
        (export.clone(), 0, "not a declaration"),
    ] {
        let error = read(&text);
        assert!(error.to_string().contains(reason), "{error}");
        assert!(line == 0 || error.line == line, "{error}");
    }
}

/// `fun (P : Nat → Type) (x : T) (y : P 0) => x y`, where `T` computes to
/// `P 0 → P (2 ^ bits - 1)`. The type has that number.
fn with_large_number(export: &str, bits: u64) -> String {
    let mut terms = Terms::of(export);
    let mut levels = terms.lines.iter().filter(|line| line.contains("\"il\":")).count();
    let mut succ = |terms: &mut Terms, level: usize| {
        let found = terms.lines.iter().find_map(|line| {
            let record: Value = serde_json::from_str(line).unwrap();
            (record["succ"].as_u64() == Some(level as u64)).then(|| record["il"].as_u64().unwrap())
        });
        found.unwrap_or_else(|| {
            levels += 1;
            terms.lines.push(format!("{{\"il\":{levels},\"succ\":{level}}}"));
            levels as u64
        })
    };
    let one = succ(&mut terms, 0);
    let two = succ(&mut terms, one as usize);
    let [nat, rec, shift] = ["Nat", "Nat.rec", "Nat.shiftLeft"].map(|path| terms.name(path));
    let mut add = |record: String| terms.add(&record);
    let nat = add(format!("\"const\":{{\"name\":{nat},\"us\":[]}}"));
    let rec = add(format!("\"const\":{{\"name\":{rec},\"us\":[{two}]}}"));
    let shift = add(format!("\"const\":{{\"name\":{shift},\"us\":[]}}"));
    let sort = add(format!("\"sort\":{one}"));
    let [zero, first, bits] = [0, 1, bits].map(|value| add(format!("\"natVal\":\"{value}\"")));
    let [b0, b1, b2, b3] = [0, 1, 2, 3].map(|index| add(format!("\"bvar\":{index}")));
    let mut apply = |function: u64, arguments: &[u64]| {
        arguments.iter().fold(function, |function, argument| {
            add(format!("\"app\":{{\"arg\":{argument},\"fn\":{function}}}"))
        })
    };
    let large = apply(shift, &[first, bits]);
    let at_zero = [b0, b1, b2].map(|family| apply(family, &[zero]));
    let (at_step, call) = (apply(b3, &[b2]), apply(b1, &[b0]));
    let mut bind = |kind: &str, ty: u64, body: u64| {
        add(format!(
            "\"{kind}\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":0,\"type\":{ty}}}"
        ))
    };
    let family = bind("forallE", nat, sort);
    let motive = bind("lam", nat, sort);
    let step = bind("forallE", at_zero[2], at_step);
    let step = bind("lam", sort, step);
    let step = bind("lam", nat, step);
    let call = bind("lam", at_zero[1], call);
    let x = {
        let mut apply = |function: u64, argument: u64| {
            add(format!("\"app\":{{\"arg\":{argument},\"fn\":{function}}}"))
        };
        [motive, at_zero[0], step, large].into_iter().fold(rec, &mut apply)
    };
    let mut bind = |ty: u64, body: u64| {
        add(format!(
            "\"lam\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":0,\"type\":{ty}}}"
        ))
    };
    let term = bind(x, call);
    let term = bind(family, term);
    terms.text(term)
}

/// The time for writing a number grows with the square of its size, and counts.
#[test]
fn large_numbers_are_not_written_too_late() {
    let export = source("rules-4.37.0");
    let environment = environment(&export);
    let report = accept(&environment);
    let ask = |bits: u64, timeout: Duration| {
        let text = with_large_number(&export, bits);
        let term = environment.read_term(text.as_bytes()).unwrap();
        environment.check_type(&report, &term, timeout)
    };
    let mut text = Vec::new();
    emit_term(&ask(100, LONG).unwrap(), &mut text).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(text.contains("\"1267650600228229401496703205375\""), "{text}");

    let start = std::time::Instant::now();
    let error = ask(8_388_000, Duration::from_secs(1)).unwrap_err();
    assert!(matches!(&error, TermError::Unfinished(reason) if reason == "out of time"), "{error}");
    assert!(start.elapsed() < Duration::from_secs(15), "{:?}", start.elapsed());
}
