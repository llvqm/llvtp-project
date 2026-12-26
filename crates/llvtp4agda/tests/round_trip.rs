use llvtp_ir::{
    Constructor, Decl, Expr, Head, InductiveBlock, InductiveType, Library, Limits, Module,
    ModuleBuilder, ModuleDigests, Name, NameId, decode, encode_within,
};
use llvtp_theory::Manifest;
use llvtp_theory::agda::{Function, Node};
use llvtp4agda::{EmitError, EmitSource, Emitter, Source, import};

/// What Agda 2.9.0 made of the files in `tests/fixtures/agda`.
const TRANSPORT: &str = include_str!("../../../tests/fixtures/agda/transport.ndjson");
const NATURAL: &str = include_str!("../../../tests/fixtures/agda/natural.ndjson");

fn read(text: &str) -> Module {
    import(&Manifest::agda(), &Limits::default(), text.as_bytes()).unwrap()
}

fn emit(module: &Module) -> Result<Source, EmitError> {
    let digests = ModuleDigests::compute(module, &Limits::default()).unwrap();
    let mut emitter = Box::new(Emitter::new());
    emitter.module(module, &digests)?;
    emitter.finish()
}

/// Changes a text that is there exactly once.
fn change(text: &str, old: &str, new: &str) -> String {
    assert_eq!(text.matches(old).count(), 1, "{old}");
    text.replace(old, new)
}

#[test]
fn source_says_all_that_is_stored() {
    let source = emit(&read(TRANSPORT)).unwrap();
    assert_eq!(source.library, ["Transport"]);
    let expected = "\
{-# OPTIONS --safe --without-K --double-check --no-import-sorts -W error #-}
-- Written by LLVTP.
module Transport where
import Agda.Primitive
import Agda.Builtin.Equality

transport : ({a : Agda.Primitive.Level} -> ({b : Agda.Primitive.Level} -> \
((A : (Agda.Primitive.Set a)) -> ((F : ((_ : A) -> (Agda.Primitive.Set b))) -> \
((x : A) -> ((y : A) -> ((e : (Agda.Builtin.Equality._≡_ {a} {A} x y)) -> \
((u : (F x)) -> (F y)))))))))
transport {a} {b} A F x .(x) (Agda.Builtin.Equality._≡_.refl) u = u
";
    assert!(source.text.starts_with(expected), "{}", source.text);
    let names: Vec<&str> = source.declarations.iter().map(|(name, _)| &**name).collect();
    let equality = "Agda.Builtin.Equality._≡_";
    assert_eq!(names, [equality, "Transport.transport", "Transport.transport-refl"]);

    let source = emit(&read(NATURAL)).unwrap();
    for expected in [
        "\ndata N : (Agda.Primitive.Set Agda.Primitive.lzero) where\n  zero : N\n  suc : ((_ : N) -> N)\n",
        "\nadd (N.zero) m = m\nadd (N.suc n) m = (N.suc (add n m))\n",
        "\nadd-zero (N.suc n) = (suc-equal (add n N.zero) n (add-zero n))\n",
    ] {
        assert!(source.text.contains(expected), "{}", source.text);
    }
}

#[test]
fn containers_keep_everything() {
    let limits = Limits::default();
    for text in [TRANSPORT, NATURAL, include_str!("../../../tests/fixtures/agda/lists.ndjson")] {
        let module = read(text);
        let bytes = encode_within(&module, &Library::new(), &limits).unwrap();
        let decoded = decode(&bytes, &limits).unwrap().module;
        assert_eq!(emit(&decoded), emit(&module));
    }
}

/// Digests tell apart what Agda tells apart.
#[test]
fn every_part_of_a_clause_counts() {
    let digest = |text: &str| {
        let source = emit(&read(text)).unwrap();
        source.declarations.last().unwrap().1
    };
    let original = digest(NATURAL);
    let first = r#""patterns":"c Natural.N.zero k - v 0 ","kinds":"vv","result":"v 0 ""#;
    let of_type = r#"[{"variables":[{"name":"m","hidden":false,"type":"c Natural.N "}]"#;
    let clauses = NATURAL.lines().nth(3).unwrap().split_once(r#""clauses":["#).unwrap().1;
    let (one, two) = clauses.strip_suffix("]}}").unwrap().split_once("},{\"variables\"").unwrap();
    let swapped = format!("{{\"variables\"{two},{one}}}");
    for (old, new) in [
        (first, first.replace(r#""result":"v 0 ""#, r#""result":"c Natural.N.zero ""#)),
        (of_type, of_type.replace("c Natural.N ", "z S ")),
        // Agda tries clauses in this order.
        (&format!("{one}}},{{\"variables\"{two}"), swapped),
    ] {
        assert_ne!(digest(&change(NATURAL, old, &new)), original, "{new}");
    }
}

#[test]
fn damaged_exports_are_errors() {
    let end = "{\"end\":{\"declarations\":3}}\n";
    let function = r#""name":"Transport.transport-refl","#;
    let cases = [
        (change(TRANSPORT, end, ""), "not complete"),
        (change(TRANSPORT, end, end.trim_end()), "no end"),
        (change(TRANSPORT, end, "{\"end\":{\"declarations\":4}}\n"), "declarations are missing"),
        (format!("{TRANSPORT}{end}"), "after the end"),
        (change(TRANSPORT, r#""agda":"2.9.0""#, r#""agda":"2.9.1""#), "no theory revision"),
        (change(TRANSPORT, r#""version":"1.0""#, r#""version":"0.1""#), "unknown format"),
        (TRANSPORT.split_once('\n').unwrap().1.to_owned(), "metadata"),
        (String::new(), "not complete"),
        (change(TRANSPORT, function, &format!(r#"{function}"more":1,"#)), "unknown field"),
        (change(TRANSPORT, end, "{}\n"), "has to have one declaration"),
        (change(TRANSPORT, function, r#""name":"Transport.transport","#), "is declared twice"),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"""#), "not one term"),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"v 0 v 0 ""#), "not one term"),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"v 0 a ""#), "too few operands"),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"v""#), "no operand"),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"v -1 ""#), "is not an index"),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"w ""#), "unknown word"),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"c f ""#), "not declared yet"),
        // Whether arguments are hidden has to be what the type says.
        (change(TRANSPORT, "hhvvvvvv", "hvvvvvvv"), "hidden where the type is not"),
        (change(TRANSPORT, "hhvvvvvv", "hhvvvvv"), "other patterns than it says"),
        (change(NATURAL, "c Natural.add v 1 a", "c Natural.add v 1 A"), "is hidden is not clear"),
        (change(NATURAL, "zero k - v 0", "zero k v v 0"), "no kinds"),
        (change(NATURAL, "c Natural.N.suc v 1 k -v", "v 1 v 1 k -v"), "no constructor"),
    ];
    for (text, expected) in cases {
        let error = import(&Manifest::agda(), &Limits::default(), text.as_bytes());
        let error = error.unwrap_err().to_string();
        assert!(error.contains(expected), "{expected}: {error}");
    }
}

/// `data T : Set where c : T` and `f : (v : T) → T`, `f v = v`, under other names.
fn named(library: &[&str], ty: &str, ctor: &str, variable: &str) -> Module {
    let mut builder = ModuleBuilder::new(Limits::default());
    let mut name = |prefix, part: &str| {
        let part = builder.string(part).unwrap();
        builder.name(Name::Str(prefix, part)).unwrap()
    };
    let library = library.iter().fold(NameId::ANONYMOUS, |prefix, part| name(prefix, part));
    let ty_name = name(library, ty);
    let [ctor, function] = [name(ty_name, ctor), name(library, "f")];
    let variable = name(NameId::ANONYMOUS, variable);
    let none = builder.levels(&[]).unwrap();
    let zero = builder.ext(Node::Zero.node()).unwrap();
    let set = builder.ext(Node::Set(zero).node()).unwrap();
    let ty = builder.expr(Expr::Const(ty_name, none)).unwrap();
    let head = |name, ty| Head { name, level_params: Box::default(), ty };
    let block = InductiveBlock {
        types: Box::new([InductiveType {
            head: head(ty_name, set),
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            is_unsafe: false,
            all: Box::default(),
            ctors: Box::new([ctor]),
        }]),
        ctors: Box::new([Constructor {
            head: head(ctor, ty),
            inductive: ty_name,
            index: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }]),
        recursors: Box::default(),
    };
    builder.add_decl(Decl::Inductive(Box::new(block))).unwrap();
    let info = llvtp_ir::BinderInfo::Default;
    let bound = builder.expr(Expr::BVar(0)).unwrap();
    let clause = Node::Clause { patterns: vec![bound], body: bound }.node();
    let clause = builder.ext(clause).unwrap();
    let clause = builder.expr(Expr::Lam { name: variable, info, ty, body: clause }).unwrap();
    let pi = builder.expr(Expr::Pi { name: variable, info, ty, body: ty }).unwrap();
    builder.add_decl(Function { head: head(function, pi), clauses: vec![clause] }.decl()).unwrap();
    builder.finish(read(TRANSPORT).meta().clone())
}

/// What is not certainly a name must never be part of the source.
#[test]
fn only_names_are_written_as_names() {
    let good = emit(&named(&["A", "B"], "T", "c", "v")).unwrap();
    assert!(good.text.contains("\nmodule A.B where\n"), "{}", good.text);
    assert!(good.text.contains("\nf : ((v : T) -> T)\nf v = v\n"), "{}", good.text);
    for bad in [
        "x = x\npostulate y",
        "x.y",
        "x y",
        "x--",
        "x->y",
        "-x",
        "x-",
        "x{-",
        "x;",
        "x_",
        "_",
        "≡",
        "é",
        "'x",
        "0",
        "",
        "where",
        "let",
        "Set",
        "Prop",
        "to",
    ] {
        for module in [
            named(&["A", bad], "T", "c", "v"),
            named(&["A"], bad, "c", "v"),
            named(&["A"], "T", bad, "v"),
            named(&["A"], "T", "c", bad),
        ] {
            let error = emit(&module).expect_err(bad).to_string();
            assert!(error.contains("is not a plain identifier"), "{bad}: {error}");
        }
    }
    // Files of these names are there already, whatever the file system makes of them.
    // This is also why Agda's own numbers, on which it has special rules, cannot be used.
    for library in ["Agda", "agda", "LlvtpRun", "llvtpexport"] {
        let error = emit(&named(&[library, "X"], "T", "c", "v")).unwrap_err().to_string();
        assert!(error.contains("a library cannot be called"), "{error}");
    }
}

/// A variable with the name of something else would hide it.
#[test]
fn variables_get_other_names_than_constants() {
    let hides = |variable: &str, expected: &str| {
        let source = emit(&named(&["A"], "T", "c", variable)).unwrap();
        assert!(source.text.contains(expected), "{}", source.text);
    };
    hides("f", "\nf : ((f0 : T) -> T)\nf f0 = f0\n");
    hides("T", "\nf : ((T0 : T) -> T)\nf T0 = T0\n");
    hides("c", "\nf : ((c0 : T) -> T)\nf c0 = c0\n");
}

#[test]
fn what_does_not_fit_is_not_written() {
    for (text, expected) in [
        (
            change(NATURAL, "c Natural.N.suc v 1 k -v v 0 ", "c Natural.N.suc k - v 0 "),
            "a pattern does not fit its constructor",
        ),
        (
            change(NATURAL, "c Natural.N.suc v 1 k -v v 0 ", "c Natural.add v 1 k -v v 0 "),
            "a pattern has no constructor",
        ),
        (change(TRANSPORT, r#""result":"v 0 ""#, r#""result":"v 6 ""#), "unbound variable"),
    ] {
        let module = import(&Manifest::agda(), &Limits::default(), text.as_bytes());
        let error = match module {
            Ok(module) => emit(&module).expect_err(expected).to_string(),
            Err(error) => error.to_string(),
        };
        assert!(error.contains(expected), "{expected}: {error}");
    }
}

/// Small files must not cause much work.
#[test]
fn work_is_limited() {
    // Each term is in the next one twice, 60 times.
    let mut builder = ModuleBuilder::new(Limits::default());
    let mut name = |prefix, part: &str| {
        let part = builder.string(part).unwrap();
        builder.name(Name::Str(prefix, part)).unwrap()
    };
    let library = name(NameId::ANONYMOUS, "T");
    let f = name(library, "f");
    let ty = builder.ext(Node::Level.node()).unwrap();
    let mut term = builder.ext(Node::Zero.node()).unwrap();
    for _ in 0..60 {
        term = builder.ext(Node::Max(term, term).node()).unwrap();
    }
    let clause = Node::Clause { patterns: Vec::new(), body: term }.node();
    let clause = builder.ext(clause).unwrap();
    let head = Head { name: f, level_params: Box::default(), ty };
    builder.add_decl(Function { head, clauses: vec![clause] }.decl()).unwrap();
    let module = builder.finish(read(TRANSPORT).meta().clone());
    let error = emit(&module).unwrap_err().to_string();
    assert!(error.contains("too large"), "{error}");
}
