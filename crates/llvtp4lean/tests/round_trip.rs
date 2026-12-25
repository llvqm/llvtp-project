use std::collections::BTreeSet;
use std::path::Path;

use llvtp_ir::{IrError, Library, Limits, Module, ModuleDigests, decode, encode};
use llvtp_theory::Manifest;
use llvtp4lean::{Emitter, ImportError, ImportErrorKind, Importer, emit, emit_term, read_term};

const VERSIONS: [&str; 3] = ["4.35.0", "4.36.0", "4.37.0"];

fn fixture(version: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    std::fs::read_to_string(dir.join(format!("core-{version}.ndjson"))).unwrap()
}

/// Adds the modules of an export to a library and returns them.
fn read_into(
    library: &mut Library,
    text: &str,
    module_terms: usize,
    limits: &Limits,
) -> Result<Vec<Module>, ImportError> {
    let manifest = Manifest::lean4();
    let mut importer = Importer::new(&manifest, limits.clone(), module_terms, text.as_bytes());
    let mut modules = Vec::new();
    while let Some(imported) = importer.next_module(library)? {
        modules.push(imported.module);
    }
    Ok(modules)
}

fn read(text: &str) -> Result<Module, ImportError> {
    let limits = Limits::default();
    let mut modules = read_into(&mut Library::new(), text, usize::MAX, &limits)?;
    assert_eq!(modules.len(), 1);
    Ok(modules.remove(0))
}

fn write(module: &Module) -> String {
    let mut out = Vec::new();
    emit(module, &mut out).unwrap();
    String::from_utf8(out).unwrap()
}

fn write_all(modules: &[Module]) -> String {
    let mut emitter = Emitter::new(Vec::new(), &Limits::default());
    modules.iter().for_each(|module| emitter.module(module).unwrap());
    String::from_utf8(emitter.finish().unwrap()).unwrap()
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
    for version in VERSIONS {
        let source = fixture(version);
        let module = read(&source).unwrap();
        assert_eq!(module.meta().producer_version, version);

        let stored = decode(&encode(&module), &Limits::default()).unwrap().module;
        let emitted = write(&stored);
        // Same records as Lean wrote, apart from order and numbering.
        assert_eq!(shape(&emitted), shape(&source), "{version}");
        assert_eq!(encode(&read(&emitted).unwrap()), encode(&module), "{version}");
    }
}

/// Lean writes a level for every universe parameter, and nanoda relies on that.
#[test]
fn unused_universe_parameters_are_written() {
    let source = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"8ace68f13a4e75a6379035dc8cb6366221ca8c1d","version":"4.37.0"}}}
{"in":1,"str":{"pre":0,"str":"a"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"il":1,"param":2}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[2],"name":1,"type":0}}
"#;
    let module = read(source).unwrap();
    let emitted = write(&module);
    assert_eq!(shape(&emitted), shape(source));
    assert_eq!(encode(&read(&emitted).unwrap()), encode(&module));
}

/// However an export is divided, the digests and what checkers see are the same.
#[test]
fn division_is_only_packaging() {
    let source = fixture("4.35.0");
    let whole = read(&source).unwrap();
    let expected = ModuleDigests::compute(&whole, &Limits::default()).unwrap().module();
    let mut last = usize::MAX;
    for module_terms in [1, 10, 100, 1000] {
        let mut library = Library::new();
        let modules = read_into(&mut library, &source, module_terms, &Limits::default()).unwrap();
        assert!(1 < modules.len() && modules.len() < last, "{} modules", modules.len());
        last = modules.len();
        assert_eq!(library.digest(0), expected, "{module_terms}");
        let emitted = write_all(&modules);
        assert_eq!(shape(&emitted), shape(&source), "{module_terms}");
        assert_eq!(encode(&read(&emitted).unwrap()), encode(&whole), "{module_terms}");
    }
}

#[test]
fn exports_build_on_what_is_there() {
    let source = fixture("4.35.0");
    let limits = Limits::default();
    let mut whole = Library::new();
    read_into(&mut whole, &source, usize::MAX, &limits).unwrap();

    // A shorter export is the beginning of a longer one.
    let at = source.find("{\"thm\"").unwrap();
    let mut library = Library::new();
    read_into(&mut library, &source[..at], usize::MAX, &limits).unwrap();
    let base = library.len();
    assert!(0 < base && base < whole.len());
    let added = read_into(&mut library, &source, 100, &limits).unwrap();
    assert!(added.len() > 1 && added.iter().any(|module| !module.imports().is_empty()));
    assert_eq!((library.len(), library.digest(0)), (whole.len(), whole.digest(0)));

    let nothing = read_into(&mut library, &source, 100, &limits).unwrap();
    assert!(nothing.len() == 1 && nothing[0].decls().is_empty());
    assert_eq!(library.digest(0), whole.digest(0));
}

/// Terms for `small`: `P`, `P -> P`, the identity on `P` and two proofs of `P`.
const SMALL: &str = r#"{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"x"}}
{"in":3,"str":{"pre":0,"str":"y"}}
{"in":4,"str":{"pre":0,"str":"p"}}
{"in":5,"str":{"pre":0,"str":"id"}}
{"in":6,"str":{"pre":0,"str":"t"}}
{"in":7,"str":{"pre":0,"str":"new"}}
{"ie":0,"sort":0}
{"const":{"name":1,"us":[]},"ie":1}
{"forallE":{"binderInfo":"default","body":1,"name":2,"type":1},"ie":2}
{"bvar":0,"ie":3}
{"ie":4,"lam":{"binderInfo":"default","body":3,"name":2,"type":1}}
{"ie":5,"lam":{"binderInfo":"implicit","body":3,"name":3,"type":1}}
{"const":{"name":4,"us":[]},"ie":6}
{"const":{"name":5,"us":[]},"ie":7}
{"app":{"arg":6,"fn":7},"ie":8}
{"const":{"name":6,"us":[]},"ie":9}
{"const":{"name":7,"us":[]},"ie":10}
{"app":{"arg":10,"fn":4},"ie":11}
"#;

fn axiom(name: u32, ty: u32) -> String {
    format!(r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{name},"type":{ty}}}}}"#)
}

fn definition(name: u32, ty: u32, value: u32) -> String {
    let head = format!(r#""levelParams":[],"name":{name},"safety":"safe","type":{ty}"#);
    format!(r#"{{"def":{{"all":[{name}],"hints":"abbrev",{head},"value":{value}}}}}"#)
}

fn theorem(name: u32, ty: u32, value: u32) -> String {
    let head = format!(r#""all":[{name}],"levelParams":[],"name":{name}"#);
    format!(r#"{{"thm":{{{head},"type":{ty},"value":{value}}}}}"#)
}

/// Lean writes some declarations differently from one export to the next. A
/// base is still good if what others can rely on is the same.
#[test]
fn repeated_declarations_must_agree() {
    let meta = fixture("4.35.0").lines().next().unwrap().to_owned();
    let small = |decls: &[String]| format!("{meta}\n{SMALL}{}\n", decls.join("\n"));
    let base = [axiom(1, 0), axiom(4, 1), definition(5, 2, 4), theorem(6, 1, 6)];
    let limits = Limits::default();
    let with = |decls: &[String]| {
        let mut library = Library::new();
        read_into(&mut library, &small(&base), usize::MAX, &limits).unwrap();
        let first = library.len();
        let added = read_into(&mut library, &small(decls), usize::MAX, &limits)?;
        Ok::<_, ImportError>((library.digest(0), library.digest(first), added))
    };
    let user = theorem(7, 1, 9);
    let (digest, _, added) = with(&[&base[..], std::slice::from_ref(&user)].concat()).unwrap();
    assert_eq!(added[0].decls().len(), 1);

    // Another binder in `id`, and another proof of `t`. The base's are kept.
    let other = definition(5, 2, 5);
    let decls = [base[0].clone(), base[1].clone(), other, theorem(6, 1, 8), user.clone()];
    assert_eq!(with(&decls).unwrap().0, digest);
    // The other proof may use what only this export has.
    let decls = [base[0].clone(), base[1].clone(), axiom(7, 1), theorem(6, 1, 11)];
    let (_, added, _) = with(&decls).unwrap();
    assert_eq!(added, with(&[axiom(7, 1)]).unwrap().1);

    let conflict = |decls: &[String], name: &str| match with(decls).unwrap_err().kind {
        ImportErrorKind::Conflict { constant } => assert_eq!(constant, name),
        kind => panic!("{kind:?}"),
    };
    conflict(&[axiom(1, 1)], "P"); // does not even exist yet
    conflict(&[axiom(4, 0)], "p"); // another type
    conflict(&[definition(5, 2, 7)], "id"); // another value
    conflict(&[definition(5, 2, 10)], "id"); // one that is not in the base
    conflict(&[theorem(6, 2, 4)], "t"); // another statement
    conflict(&[axiom(6, 1)], "t"); // not proved
    conflict(&[definition(6, 1, 6)], "t"); // not a theorem
    let error = with(&[axiom(4, 1), axiom(4, 1)]).unwrap_err();
    assert!(
        matches!(error.kind, ImportErrorKind::Ir(IrError::DuplicateConstant { .. })),
        "{error}"
    );
}

/// A block of which the base has only a part is a conflict.
#[test]
fn blocks_are_repeated_as_a_whole() {
    let source = fixture("4.35.0");
    let limits = Limits::default();
    let at = source.find("{\"inductive\"").unwrap();
    let end = at + source[at..].find('\n').unwrap() + 1;
    let meta = source.lines().next().unwrap();
    for name in ["Nat", "Nat.succ", "Nat.rec"] {
        let mut lines = vec![meta.to_owned()];
        let mut prefix = 0;
        for (at, part) in name.split('.').enumerate() {
            let id = at + 1;
            lines.push(format!(r#"{{"in":{id},"str":{{"pre":{prefix},"str":"{part}"}}}}"#));
            prefix = id;
        }
        lines.push(r#"{"ie":0,"sort":0}"#.into());
        lines.push(axiom(prefix as u32, 0));
        let mut library = Library::new();
        read_into(&mut library, &(lines.join("\n") + "\n"), 1, &limits).unwrap();
        let error = read_into(&mut library, &source[..end], 1, &limits).unwrap_err();
        assert!(matches!(error.kind, ImportErrorKind::Conflict { .. }), "{name}: {error}");
    }
}

/// Long lines need a lot of memory before there are many of them.
#[test]
fn memory_is_limited_with_long_lines() {
    let meta = fixture("4.35.0").lines().next().unwrap().to_owned();
    let line = |id: usize| format!(r#"{{"ie":{id},"strVal":"{id}{}"}}"#, "x".repeat(300_000));
    let source = std::iter::once(meta)
        .chain((0..100).map(line))
        .fold(String::new(), |all, line| all + &line + "\n");
    let limits = Limits { memory: 4 << 20, ..Limits::default() };
    let error = read_into(&mut Library::new(), &source, usize::MAX, &limits).unwrap_err();
    assert!(matches!(&error.kind, ImportErrorKind::Ir(IrError::Limit { what: "memory", .. })));
    // Four megabytes are fourteen lines, and four lines pass between two looks.
    assert!((8..=22).contains(&error.line), "{}", error.line);
}

/// An export whose terms do not fit into the memory that is allowed.
#[test]
fn memory_is_limited() {
    let meta = fixture("4.35.0").lines().next().unwrap().to_owned();
    let mut source = format!("{meta}\n");
    source += "{\"ie\":0,\"sort\":0}\n{\"bvar\":0,\"ie\":1}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n";
    let mut term = 1;
    for block in 0..200 {
        let name = block + 2;
        source += &format!("{{\"in\":{name},\"num\":{{\"i\":{block},\"pre\":1}}}}\n");
        // Each block refers to one that was written long before.
        let mut body = 1 + block / 2 * 500;
        for _ in 0..500 {
            term += 1;
            let binder = format!(r#""binderInfo":"default","body":{body},"name":{name},"type":0"#);
            source += &format!("{{\"forallE\":{{{binder}}},\"ie\":{term}}}\n");
            body = term;
        }
        source += &axiom(name, term);
        source += "\n";
    }
    let read = |memory: u64, module_terms: usize| {
        let limits = Limits { memory, ..Limits::default() };
        let mut library = Library::new();
        let modules = read_into(&mut library, &source, module_terms, &limits)?;
        Ok::<_, ImportError>((modules.len(), library.digest(0)))
    };
    let (one, expected) = read(1 << 30, usize::MAX).unwrap();
    assert_eq!(one, 1);
    let (many, digest) = read(8 << 20, 5000).unwrap();
    assert!(many > 10, "{many}");
    assert_eq!(digest, expected);
    for (memory, module_terms) in [(8 << 20, usize::MAX), (1 << 20, 5000), (1, 1)] {
        let error = read(memory, module_terms).unwrap_err();
        let limited = |limit| IrError::Limit { what: "memory", limit };
        let limited =
            matches!(&error.kind, ImportErrorKind::Ir(found) if *found == limited(memory));
        assert!(limited, "{error}");
        assert!(error.line > 1, "{error}");
    }
}

#[test]
fn sources_are_not_mixed() {
    let [old, new] = ["4.36.0", "4.37.0"].map(|version| read(&fixture(version)).unwrap());
    let mut emitter = Emitter::new(Vec::new(), &Limits::default());
    emitter.module(&old).unwrap();
    let error = emitter.module(&new).unwrap_err();
    assert!(matches!(error, llvtp4lean::EmitError::MixedSources), "{error}");
}

#[test]
fn fixtures_cover_the_format() {
    let kinds: BTreeSet<String> = (fixture("4.37.0").lines())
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
    let meta = fixture("4.37.0").lines().next().unwrap().to_owned();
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

fn import_error(edit: impl FnOnce(&mut Vec<String>)) -> ImportError {
    let mut lines: Vec<String> = fixture("4.37.0").lines().map(str::to_owned).collect();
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
    let error = import_error(|lines| lines[0] = lines[0].replace("8ace68f", "0000000"));
    assert!(matches!(error.kind, Kind::UnknownProducer { .. }), "{error}");

    // Leaving out any one record breaks a later reference or the numbering,
    // unless nothing after it uses it.
    let source = fixture("4.37.0");
    let nat = source.lines().position(|line| line.starts_with("{\"inductive\"")).unwrap();
    let error = import_error(|lines| drop(lines.remove(nat)));
    assert!(matches!(error.kind, Kind::Ir(llvtp_ir::IrError::UnknownConstant { .. })), "{error}");
}

#[test]
fn unterminated_exports_are_rejected() {
    let source = fixture("4.37.0");
    assert!(matches!(read("").unwrap_err().kind, ImportErrorKind::Record(_)));
    let cut = &source[..source.len() - 1];
    assert!(matches!(read(cut).unwrap_err().kind, ImportErrorKind::Unterminated));
    let cut = &source[..source.len() / 2];
    assert!(matches!(read(cut).unwrap_err().kind, ImportErrorKind::Unterminated));
}

/// Every line with a term, taken as the last one, is a term by itself.
#[test]
fn single_terms_round_trip() {
    let read = |text: &str| read_term(&Manifest::lean4(), &Limits::default(), text.as_bytes());
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/abi/1.0");
    let (mut closed, mut open) = (0, 0);
    for name in ["statement.ndjson", "proof.ndjson"] {
        let text = std::fs::read_to_string(dir.join(name)).unwrap();
        let ends = text.match_indices('\n').map(|(at, _)| at + 1);
        for end in ends.filter(|end| text[..*end].lines().last().unwrap().contains("\"ie\"")) {
            let term = match read(&text[..end]) {
                Ok(term) => term,
                Err(error) => {
                    assert!(error.to_string().contains("unbound variable"), "{error}");
                    open += 1;
                    continue;
                }
            };
            let mut written = Vec::new();
            emit_term(&term, &mut written).unwrap();
            let again = read(std::str::from_utf8(&written).unwrap()).unwrap();
            assert_eq!(again, term);
            closed += 1;
        }
    }
    assert!(closed > 20 && open > 5, "{closed} {open}");
    // Declarations and what is written for them are not terms.
    let error = read(&fixture("4.37.0")).unwrap_err();
    assert!(error.to_string().contains("not a declaration"), "{error}");
}
