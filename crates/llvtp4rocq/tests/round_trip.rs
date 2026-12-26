use llvtp_ir::{Expr, Library, Limits, Module, ModuleDigests, decode, encode_within};
use llvtp_theory::Manifest;
use llvtp_theory::rocq::{Constant, Match};
use llvtp4rocq::{EmitError, EmitSource, Emitter, Source, import};

/// What Rocq 9.3.1 made of `tests/fixtures/rocq/Transport.v`.
const TRANSPORT: &str = include_str!("../../../tests/fixtures/rocq/transport.ndjson");

const NATURAL: &str = include_str!("../../../tests/fixtures/rocq/natural.ndjson");

fn read(text: &str) -> Module {
    import(&Manifest::rocq(), &Limits::default(), text.as_bytes()).unwrap()
}

fn emit(module: &Module) -> Result<Source, EmitError> {
    let digests = ModuleDigests::compute(module, &Limits::default()).unwrap();
    let mut emitter = Box::new(Emitter::new());
    emitter.module(module, &digests)?;
    emitter.finish()
}

/// Changes a text that is there exactly once.
fn change(old: &str, new: &str) -> String {
    assert_eq!(TRANSPORT.matches(old).count(), 1, "{old}");
    TRANSPORT.replace(old, new)
}

#[test]
fn a_match_keeps_how_its_type_depends_on_the_index() {
    let module = read(TRANSPORT);
    let nodes: Vec<Match> = (module.exprs().iter())
        .filter_map(|&expr| match expr {
            Expr::Ext(id) => Some(Match::read(module.ext(id)).unwrap()),
            _ => None,
        })
        .collect();
    let [node] = &nodes[..] else { panic!("there is one match") };
    // Under A, F, x, y, e and u it binds y' and then the equation, so this is `F y'`.
    // It would be `F y` with 4 and `F x` with 5.
    assert_eq!(node.result.binders, 2);
    let Expr::App(family, index) = module.expr(node.result.expr) else { panic!() };
    assert_eq!((module.expr(family), module.expr(index)), (Expr::BVar(6), Expr::BVar(1)));
    assert_eq!((node.branches.len(), node.branches[0].binders), (1, 0));
}

#[test]
fn source_says_all_that_is_stored() {
    let module = read(TRANSPORT);
    let source = emit(&module).unwrap();
    assert_eq!(source.library, ["Transport"]);
    let expected = "\
(* Written by LLVTP. *)
Require Corelib.Init.Logic.

Definition transport@{u0 u1 | Set < u0, Set < u1, Set < Corelib.Init.Logic.eq.u0} :
  (forall A : Type@{u0}, (forall F : (forall _ : A, Type@{u1}), (forall x : A, \
(forall y : A, (forall e : (@Corelib.Init.Logic.eq A x y), (forall u : (F x), (F y))))))) :=
  (fun A : Type@{u0} => (fun F : (forall _ : A, Type@{u1}) => (fun x : A => \
(fun y : A => (fun e : (@Corelib.Init.Logic.eq A x y) => (fun u : (F x) => \
(match e as e_0_ in @Corelib.Init.Logic.eq _ _ i_0_ return (F i_0_) with \
| @Corelib.Init.Logic.eq_refl _ _ => u end))))))).
";
    assert!(source.text.starts_with(expected), "{}", source.text);
    assert!(source.text.contains("\nTheorem transport_refl@{u0 u1 | "));
    assert!(source.text.contains("u0 <= Transport.transport.u0"));
    // A proof is not followed by tactics.
    assert!(source.text.contains(".\nProof\n  (fun A : Type@{u0} => "));
    let names: Vec<&str> = source.declarations.iter().map(|(name, _)| &**name).collect();
    assert_eq!(names, ["Corelib.Init.Logic.eq", "Transport.transport", "Transport.transport_refl"]);
}

#[test]
fn recursion_says_which_argument_gets_smaller() {
    let source = emit(&read(NATURAL)).unwrap();
    for expected in [
        "\nUnset Elimination Schemes.\nInductive N : Set :=\n  | zero : (N)\n  | suc : (forall _ : (N), (N)).\n",
        "  (fix f_0_ (n : (@Natural.N)) {struct n} : (forall m : (@Natural.N), (@Natural.N)) := \
         (fun m : (@Natural.N) => (match n as e_0_ in @Natural.N return (@Natural.N) with \
         | @Natural.zero => m | @Natural.suc a_0_ => (@Natural.suc (f_0_ a_0_ m)) end))).\n",
    ] {
        assert!(source.text.contains(expected), "{}", source.text);
    }
    // Up to the second argument, all have to be there.
    let second = NATURAL.replace(r#""body":44},"struct":0"#, r#""body":44},"struct":1"#);
    let source = emit(&read(&second)).unwrap();
    let expected = "(fix f_0_ (n : (@Natural.N)) (m : (@Natural.N)) {struct m} : (@Natural.N) := ";
    assert!(source.text.contains(expected), "{}", source.text);
    for argument in ["2", "4294967295"] {
        let new = format!(r#""body":44}},"struct":{argument}"#);
        let text = NATURAL.replace(r#""body":44},"struct":0"#, &new);
        let error = emit(&read(&text)).unwrap_err().to_string();
        assert!(error.contains("has fewer arguments than it says"), "{error}");
    }
}

/// A match without one of its branches is an error before Rocq sees it.
#[test]
fn all_branches_have_to_be_there() {
    let branch = r#",{"binders":1,"body":41}"#;
    assert_eq!(NATURAL.matches(branch).count(), 1);
    let error = emit(&read(&NATURAL.replace(branch, ""))).unwrap_err().to_string();
    assert!(error.contains("a match does not fit the type `Natural.N`"), "{error}");
}

#[test]
fn containers_keep_everything() {
    for text in [TRANSPORT, NATURAL, include_str!("../../../tests/fixtures/rocq/lists.ndjson")] {
        contained(&read(text));
    }
}

fn contained(module: &Module) {
    let limits = Limits::default();
    let bytes = encode_within(module, &Library::new(), &limits).unwrap();
    let decoded = decode(&bytes, &limits).unwrap().module;
    assert_eq!(emit(&decoded), emit(module));
}

/// Digests tell apart what Rocq tells apart.
#[test]
fn every_part_of_a_constant_counts() {
    let digest = |text: &str| {
        let source = emit(&read(text)).unwrap();
        source.declarations.last().unwrap().1
    };
    let original = digest(TRANSPORT);
    for (old, new) in [
        (r#""value":41,"opaque":false"#, r#""value":41,"opaque":true"#),
        (r#",[7,"<=",3]"#, ""),
        (r#"[7,"<=",3]"#, r#"[7,"<",3]"#),
        (r#"{"ie":34,"app":{"fn":33,"arg":2}}"#, r#"{"ie":34,"app":{"fn":33,"arg":22}}"#),
    ] {
        assert_ne!(digest(&change(old, new)), original, "{new}");
    }
}

#[test]
fn damaged_exports_are_errors() {
    let end = "{\"end\":{\"declarations\":3}}\n";
    let without_end = change(end, "");
    let cases = [
        (without_end.clone(), "not complete"),
        (change(end, end.trim_end()), "no end"),
        (change(end, "{\"end\":{\"declarations\":4}}\n"), "declarations are missing"),
        (format!("{TRANSPORT}{end}"), "after the end"),
        (change(r#"{"ie":0,"sort":2}"#, r#"{"ie":0,"sort":2,"more":1}"#), "unknown field"),
        (change(r#"{"ie":0,"sort":2}"#, r#"{"ie":0,"sort":2,"bvar":1}"#), "one identifier"),
        (change(r#"{"ie":0,"sort":2}"#, r#"{"in":7,"sort":2}"#), "one identifier"),
        (change(r#"{"ie":0,"sort":2}"#, r#"{"ie":1,"sort":2}"#), "expected identifier 0"),
        (change(r#"{"ie":0,"sort":2}"#, r#"{"ie":0,"sort":3}"#), "level 3 is not defined"),
        (change(r#"[7,"<=",3]"#, r#"[7,"=",3]"#), "unknown relation"),
        (
            change(r#""version":"9.3.1","vo":90301"#, r#""version":"9.3.0","vo":90300"#),
            "no theory revision",
        ),
        (change(r#""version":"9.3.1""#, r#""version":"9.3.0""#), "no theory revision"),
        (change(r#""vo":90301"#, r#""vo":90300"#), "no theory revision"),
        (change(r#""version":"1.0""#, r#""version":"0.1""#), "unknown format"),
        (TRANSPORT.split_once('\n').unwrap().1.to_owned(), "metadata"),
        (String::new(), "not complete"),
    ];
    for (text, expected) in cases {
        let error = import(&Manifest::rocq(), &Limits::default(), text.as_bytes());
        let error = error.unwrap_err().to_string();
        assert!(error.contains(expected), "{expected}: {error}");
    }
}

/// Rocq's source can also write files, so what is not certainly a name must never be
/// part of it.
#[test]
fn only_names_are_written_as_names() {
    let declared = r#"{"in":10,"str":{"pre":9,"str":"transport"}}"#;
    let library = r#"{"in":9,"str":{"pre":0,"str":"Transport"}}"#;
    let bound = r#"{"in":12,"str":{"pre":0,"str":"F"}}"#;
    let universe = r#"{"in":11,"str":{"pre":10,"str":"u0"}}"#;
    for place in [declared, library, bound, universe] {
        let name = place.rsplit('"').nth(1).unwrap();
        for bad in [
            r#"x : Set. Redirect \"out\" Print Set. Definition y"#,
            "x.y",
            "x y",
            "x\\ny",
            "x(*",
            "é",
            "'x",
            "0x",
            "",
            "_",
            "match",
            "Type",
        ] {
            let text = change(place, &place.replace(&format!("\"{name}\""), &format!("\"{bad}\"")));
            let error = emit(&read(&text)).expect_err(bad).to_string();
            assert!(error.contains("is not a plain identifier"), "{bad}: {error}");
        }
    }
}

#[test]
fn what_does_not_fit_is_not_written() {
    for (old, new, expected) in [
        // The type `eq` with other universes.
        (
            r#"{"ie":7,"const":{"name":5,"us":[1]}}"#,
            r#"{"ie":7,"const":{"name":5,"us":[0]}}"#,
            "other universes than its own",
        ),
        (r#""return":{"binders":2,"#, r#""return":{"binders":1,"#, "does not fit the type"),
        (r#""branches":[{"binders":0,"body":1}]"#, r#""branches":[]"#, "does not fit the type"),
        (r#""match":{"type":32"#, r#""match":{"type":30"#, "not on an inductive type"),
        // A universe that belongs to another declaration.
        (
            r#"{"in":18,"str":{"pre":17,"str":"u0"}}"#,
            r#"{"in":18,"str":{"pre":9,"str":"u0"}}"#,
            "is not a universe of it",
        ),
    ] {
        let error = emit(&read(&change(old, new))).expect_err(new).to_string();
        assert!(error.contains(expected), "{expected}: {error}");
    }
}

#[test]
fn universe_copies_must_fit_before_reading_the_constructors() {
    use llvtp_ir::IrError;
    use llvtp4rocq::ImportErrorKind;

    let (prefix, _) = NATURAL.split_once(r#"{"inductive":"#).unwrap();
    let universes = ["1"; 128].join(",");
    // A bad constructor name makes it observable if we start building the list first.
    let constructors = [r#"{"name":99,"type":1,"fields":0}"#; 32].join(",");
    let input = format!(
        r#"{prefix}{{"inductive":{{"name":2,"universes":[{universes}],"type":0,"params":0,"indices":0,"constructors":[{constructors}]}}}}
"#
    );
    let read = |memory| {
        let limits = Limits { memory, ..Limits::default() };
        import(&Manifest::rocq(), &limits, input.as_bytes()).unwrap_err().kind
    };
    assert!(matches!(
        read(16384),
        ImportErrorKind::Ir(IrError::Limit { what: "memory", limit: 16384 })
    ));
    assert!(matches!(read(32768), ImportErrorKind::Format(message) if message.contains("name 99")));
}

/// Small files must not cause much work.
#[test]
fn work_is_limited() {
    // The type of a match is not written, but looked at. Here each is in the next one
    // twice, 60 times. That it has no type does not matter for this.
    let marker = r#"{"ie":35,"#;
    let (before, after) = TRANSPORT.split_once(marker).unwrap();
    let mut nested = before.to_owned();
    // The third term is `Prop`.
    let (mut id, mut last) = (35, 3);
    for _ in 0..60 {
        nested += &format!("{{\"ie\":{id},\"app\":{{\"fn\":7,\"arg\":{last}}}}}\n");
        nested += &format!("{{\"ie\":{},\"app\":{{\"fn\":{id},\"arg\":{last}}}}}\n", id + 1);
        nested += &format!(
            "{{\"ie\":{},\"match\":{{\"type\":{},\"return\":{{\"binders\":2,\"body\":3}},\
             \"value\":3,\"branches\":[{{\"binders\":0,\"body\":3}}]}}}}\n",
            id + 2,
            id + 1,
        );
        last = id + 2;
        id += 3;
    }
    // The declaration of the original has the last one as its value.
    let rest = after.split_once("{\"def\":").unwrap().1.split_once('\n').unwrap().0;
    nested +=
        &format!("{{\"def\":{}\n", rest.replace("\"value\":41", &format!("\"value\":{last}")));
    nested += "{\"end\":{\"declarations\":2}}\n";
    // Arguments that no constructor has, by a number only.
    let fields = change(r#""fields":0"#, r#""fields":4294967295"#)
        .replace(r#""branches":[{"binders":0,"#, r#""branches":[{"binders":4294967295,"#);
    for text in [nested, fields] {
        let error = emit(&read(&text)).unwrap_err().to_string();
        assert!(error.contains("too large"), "{error}");
    }
}

#[test]
fn malformed_constants_cannot_be_read() {
    let module = read(TRANSPORT);
    let constants: Vec<Constant> = (module.decls().iter())
        .filter_map(|decl| match decl {
            llvtp_ir::Decl::Ext(ext) => Some(Constant::read(&module, ext).unwrap()),
            _ => None,
        })
        .collect();
    assert_eq!(constants.iter().map(|c| c.is_opaque).collect::<Vec<_>>(), [false, true]);
    let llvtp_ir::Decl::Ext(ext) = &module.decls()[2] else { panic!() };
    let mut others = vec![(**ext).clone(); 5];
    others[0].tag = 2;
    others[1].payload = Box::default();
    others[2].payload[0] = 2;
    others[3].payload[1] = 2;
    others[4].exprs = ext.exprs[..ext.exprs.len() - 1].into();
    for ext in others {
        assert_eq!(Constant::read(&module, &ext), None);
    }
}
