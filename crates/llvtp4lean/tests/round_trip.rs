use std::collections::BTreeSet;
use std::path::Path;

use llvtp_ir::{Limits, Module, ModuleDigests, decode, encode};
use llvtp_theory::Manifest;
use llvtp4lean::{ImportErrorKind, emit, import};

const VERSIONS: [&str; 3] = ["4.35.0", "4.36.0", "4.37.1"];

fn fixture(version: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    std::fs::read_to_string(dir.join(format!("core-{version}.ndjson"))).unwrap()
}

fn read(text: &str) -> Result<Module, llvtp4lean::ImportError> {
    import(text.as_bytes(), &Manifest::lean4(), &Limits::default())
}

fn write(module: &Module) -> String {
    let mut out = Vec::new();
    emit(module, &mut out).unwrap();
    String::from_utf8(out).unwrap()
}

/// Records without identifiers, which may be numbered differently.
fn shape(text: &str) -> Vec<String> {
    let digitless = |line: &str| line.chars().filter(|c| !c.is_ascii_digit()).collect();
    let mut lines: Vec<String> = text.lines().skip(1).map(digitless).collect();
    lines.sort_unstable();
    lines
}

#[test]
fn exports_survive_storage() {
    for (at, version) in VERSIONS.iter().enumerate() {
        let source = fixture(version);
        let module = read(&source).unwrap();
        assert_eq!(module.meta().theory_revision as usize, at + 1);
        assert_eq!(module.meta().producer_version, *version);

        let stored = decode(&encode(&module), &Limits::default()).unwrap().module;
        let emitted = write(&stored);
        // Same records as Lean wrote, apart from order and numbering.
        assert_eq!(shape(&emitted), shape(&source), "{version}");
        assert_eq!(encode(&read(&emitted).unwrap()), encode(&module), "{version}");
    }
}

#[test]
fn fixtures_cover_the_format() {
    let kinds: BTreeSet<String> = (fixture("4.37.1").lines())
        .map(|line| {
            let value: serde_json::Value = serde_json::from_str(line).unwrap();
            let keys = value.as_object().unwrap().keys();
            keys.filter(|key| !["in", "il", "ie"].contains(&key.as_str())).cloned().collect()
        })
        .collect();
    let missing: Vec<&str> = [
        "meta",
        "str",
        "num",
        "succ",
        "max",
        "imax",
        "param",
        "bvar",
        "sort",
        "const",
        "app",
        "lam",
        "forallE",
        "letE",
        "proj",
        "natVal",
        "axiom",
        "def",
        "thm",
        "opaque",
        "quot",
        "inductive",
    ]
    .into_iter()
    .filter(|kind| !kinds.contains(*kind))
    .collect();
    assert!(missing.is_empty(), "{missing:?}");
}

#[test]
fn string_literals_survive() {
    let meta = fixture("4.37.1").lines().next().unwrap().to_owned();
    // The type is wrong on purpose: importing does not check proofs.
    let source = format!(
        "{meta}\n{}\n",
        [
            r#"{"in":1,"str":{"pre":0,"str":"a\"\\\u0000\u00e9\ud83e\udd80.b"}}"#,
            r#"{"ie":0,"strVal":"line\nbreak \u2028 \ud83e\udd80"}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
        ]
        .join("\n")
    );
    let module = read(&source).unwrap();
    let again = read(&write(&module)).unwrap();
    assert_eq!(again, module);
    let llvtp_ir::Expr::StrLit(text) = module.exprs()[0] else { panic!("not a string") };
    assert_eq!(module.string(text), "line\nbreak \u{2028} \u{1F980}");
}

#[test]
fn equal_declarations_have_equal_semantic_digests_across_versions() {
    let modules = VERSIONS.map(|version| read(&fixture(version)).unwrap());
    let digests =
        modules.each_ref().map(|m| ModuleDigests::compute(m, &Limits::default()).unwrap());
    let [first, .., last] = &modules;
    for name in ["Nat", "Nat.add", "propext", "funext", "Quot.lift"] {
        let left = first.name_index().find(name).unwrap();
        let right = last.name_index().find(name).unwrap();
        assert_eq!(
            digests[0].decl(left).semantic,
            digests[2].decl(right).semantic,
            "{name} changed; update this test if Lean changed it",
        );
    }
}

fn import_error(edit: impl FnOnce(&mut Vec<String>)) -> llvtp4lean::ImportError {
    let mut lines: Vec<String> = fixture("4.37.1").lines().map(str::to_owned).collect();
    edit(&mut lines);
    read(&(lines.join("\n") + "\n")).unwrap_err()
}

#[test]
fn malformed_exports_are_rejected() {
    use ImportErrorKind as Kind;
    let record = |line: &'static str| import_error(|lines| lines.push(line.into())).kind;
    for line in [
        r#"{"mystery":{"a":1}}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0,"extra":1}}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1}}"#,
        r#"{"bvar":0,"bvar":1,"ie":9}"#,
        r#"{"bvar":0,"sort":0,"ie":9}"#,
        r#"{"bvar":0,"ie":9,"ie":9}"#,
        r#"{"bvar":0,"il":9}"#,
        r#"{"bvar":0}"#,
        r#"{"ie":9}"#,
        r#"{"bvar":-1,"ie":9}"#,
        r#"{"bvar":null,"ie":9}"#,
        r#"{"bvar":0,"ie":9} {}"#,
        "",
        "null",
        "[1]",
    ] {
        let kind = record(line);
        assert!(matches!(kind, Kind::Record(_)), "{line}: {kind:?}");
    }
    let kind = record(r#"{"bvar":0,"ie":4000000000}"#);
    assert!(matches!(kind, Kind::BadId { space: "term", id: 4_000_000_000 }), "{kind:?}");

    let error = import_error(|lines| drop(lines.remove(0)));
    assert!(matches!(error.kind, Kind::Record(_)) && error.line == 1, "{error}");
    let error = import_error(|lines| lines.insert(1, lines[0].clone()));
    assert!(matches!(error.kind, Kind::Record(_)) && error.line == 2, "{error}");
    let error =
        import_error(|lines| lines[0] = lines[0].replace("3.1.0\"},\"lean", "3.2.0\"},\"lean"));
    assert!(matches!(error.kind, Kind::UnsupportedFormat { .. }), "{error}");
    let error = import_error(|lines| lines[0] = lines[0].replace("6be762c", "0000000"));
    assert!(matches!(error.kind, Kind::UnknownProducer { .. }), "{error}");

    // Leaving out any one record breaks a later reference or the numbering,
    // unless nothing after it uses it.
    let source = fixture("4.37.1");
    let nat = source.lines().position(|line| line.starts_with("{\"inductive\"")).unwrap();
    let error = import_error(|lines| drop(lines.remove(nat)));
    assert!(matches!(error.kind, Kind::Ir(llvtp_ir::IrError::UnknownConstant { .. })), "{error}");
}

#[test]
fn unterminated_exports_are_rejected() {
    let source = fixture("4.37.1");
    assert!(matches!(read("").unwrap_err().kind, ImportErrorKind::Record(_)));
    let cut = &source[..source.len() - 1];
    assert!(matches!(read(cut).unwrap_err().kind, ImportErrorKind::Unterminated));
    let cut = &source[..source.len() / 2];
    assert!(matches!(read(cut).unwrap_err().kind, ImportErrorKind::Unterminated));
}
