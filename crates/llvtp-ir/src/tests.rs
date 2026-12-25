use crate::*;

fn builder() -> ModuleBuilder {
    ModuleBuilder::new(Limits::default())
}

fn name(b: &mut ModuleBuilder, path: &str) -> NameId {
    path.split('.').fold(NameId::ANONYMOUS, |prefix, part| {
        let part = b.string(part).unwrap();
        b.name(Name::Str(prefix, part)).unwrap()
    })
}

fn head(b: &mut ModuleBuilder, path: &str, ty: ExprId) -> Head {
    Head { name: name(b, path), level_params: Box::new([]), ty }
}

fn prop(b: &mut ModuleBuilder) -> ExprId {
    b.expr(Expr::Sort(LevelId::ZERO)).unwrap()
}

fn constant(b: &mut ModuleBuilder, path: &str) -> ExprId {
    let name = name(b, path);
    let levels = b.levels(&[]).unwrap();
    b.expr(Expr::Const(name, levels)).unwrap()
}

fn axiom(b: &mut ModuleBuilder, path: &str, ty: ExprId) -> Result<DeclId, IrError> {
    let head = head(b, path, ty);
    b.add_decl(Decl::Axiom { head, is_unsafe: false })
}

/// `fun (binder : ty) => body`
fn lam(b: &mut ModuleBuilder, binder: &str, ty: ExprId, body: ExprId) -> ExprId {
    let name = name(b, binder);
    b.expr(Expr::Lam { name, info: BinderInfo::Default, ty, body }).unwrap()
}

fn pi(b: &mut ModuleBuilder, binder: &str, ty: ExprId, body: ExprId) -> ExprId {
    let name = name(b, binder);
    b.expr(Expr::Pi { name, info: BinderInfo::Implicit, ty, body }).unwrap()
}

fn meta() -> Meta {
    Meta {
        theory: "test".into(),
        theory_revision: 7,
        producer_name: "tests".into(),
        producer_version: "1".into(),
        ..Meta::default()
    }
}

/// A module that uses every node and declaration kind.
fn everything(binder: &str) -> Module {
    let mut b = builder();
    let prop = prop(&mut b);
    axiom(&mut b, "P", prop).unwrap();
    let p = constant(&mut b, "P");
    axiom(&mut b, "p", p).unwrap();
    let proof = constant(&mut b, "p");

    let x = b.expr(Expr::BVar(0)).unwrap();
    let id_ty = pi(&mut b, binder, p, p);
    let id = lam(&mut b, binder, p, x);
    let id_head = head(&mut b, "T.id", id_ty);
    let all = Box::new([id_head.name]);
    let (hints, safety) = (Hints::Regular(3), Safety::Safe);
    b.add_decl(Decl::Definition { head: id_head, value: id, hints, safety, all }).unwrap();

    let id = constant(&mut b, "T.id");
    let applied = b.expr(Expr::App(id, proof)).unwrap();
    let thm = head(&mut b, "T.thm", p);
    b.add_decl(Decl::Theorem { head: thm, value: applied, all: Box::new([]) }).unwrap();

    let u = name(&mut b, "u");
    let param = b.level(Level::Param(u)).unwrap();
    let one = b.level(Level::Succ(LevelId::ZERO)).unwrap();
    let max = b.level(Level::Max(param, one)).unwrap();
    let imax = b.level(Level::IMax(max, param)).unwrap();
    let sort = b.expr(Expr::Sort(imax)).unwrap();
    let poly = name(&mut b, "Poly");
    let poly_head = Head { name: poly, level_params: Box::new([u]), ty: sort };
    b.add_decl(Decl::Axiom { head: poly_head, is_unsafe: true }).unwrap();
    let levels = b.levels(&[one]).unwrap();
    let poly = b.expr(Expr::Const(poly, levels)).unwrap();

    let digits = b.string("123456789012345678901234567890").unwrap();
    let nat = b.expr(Expr::NatLit(digits)).unwrap();
    let text = b.string("a\n\"\u{1F980}").unwrap();
    let text = b.expr(Expr::StrLit(text)).unwrap();
    let type_name = name(&mut b, "Poly");
    let proj = b.expr(Expr::Proj { type_name, index: 2, value: text }).unwrap();
    let two_bound = b.expr(Expr::BVar(1)).unwrap();
    let children =
        Box::new([ExtChild { binders: 2, expr: two_bound }, ExtChild { binders: 0, expr: proj }]);
    let ext = b.ext(ExtNode { tag: 9, children, payload: Box::new([1, 2, 3]) }).unwrap();
    let (binder, body) = (name(&mut b, binder), x);
    let value =
        b.expr(Expr::Let { name: binder, nondep: true, ty: nat, value: ext, body }).unwrap();
    let opaque = head(&mut b, "T.opaque", poly);
    b.add_decl(Decl::Opaque { head: opaque, value, is_unsafe: false, all: Box::new([]) }).unwrap();

    let number = b.name(Name::Num(NameId::ANONYMOUS, 4)).unwrap();
    let quot = Head { name: number, level_params: Box::new([]), ty: prop };
    b.add_decl(Decl::Quot { head: quot, kind: QuotKind::Lift }).unwrap();

    let unit = head(&mut b, "Unit", prop);
    let unit_name = unit.name;
    let unit_const = constant(&mut b, "Unit");
    let star = head(&mut b, "Unit.star", unit_const);
    let star_name = star.name;
    let rec_ty = pi(&mut b, "t", unit_const, prop);
    let rec = head(&mut b, "Unit.rec", rec_ty);
    let block = InductiveBlock {
        types: Box::new([InductiveType {
            head: unit,
            num_params: 1,
            num_indices: 2,
            num_nested: 3,
            is_rec: false,
            is_reflexive: true,
            is_unsafe: false,
            all: Box::new([unit_name]),
            ctors: Box::new([star_name]),
        }]),
        ctors: Box::new([Constructor {
            head: star,
            inductive: unit_name,
            index: 0,
            num_params: 4,
            num_fields: 5,
            is_unsafe: false,
        }]),
        recursors: Box::new([Recursor {
            head: rec,
            num_params: 6,
            num_indices: 7,
            num_motives: 8,
            num_minors: 9,
            k: true,
            is_unsafe: false,
            all: Box::new([unit_name]),
            rules: Box::new([RecursorRule { ctor: star_name, num_fields: 10, rhs: proof }]),
        }]),
    };
    b.add_decl(Decl::Inductive(Box::new(block))).unwrap();

    let ext = head(&mut b, "T.ext", prop);
    let ext = ExtDecl { tag: 5, head: ext, exprs: Box::new([proof]), payload: Box::new([0]) };
    b.add_decl(Decl::Ext(Box::new(ext))).unwrap();
    b.finish(meta())
}

fn digests(module: &Module) -> ModuleDigests {
    ModuleDigests::compute(module, &Limits::default()).unwrap()
}

#[test]
fn round_trip_is_exact() {
    let module = everything("x");
    let bytes = encode(&module);
    let read = decode(&bytes, &Limits::default()).unwrap();
    assert_eq!(read.module, module);
    assert_eq!(encode(&read.module), bytes);
}

/// These values may change only together with a version number in
/// `ABI_VERSION`, `IR_VERSION` or the digest prefix.
#[test]
fn format_is_pinned() {
    let module = everything("x");
    let found = (sha256(&encode(&module)).to_string(), digests(&module).module().to_string());
    let expected = (GOLDEN_CONTAINER.to_owned(), GOLDEN_MODULE.to_owned());
    assert_eq!(found, expected);
}

const GOLDEN_CONTAINER: &str =
    "sha256:1c24e9da53fcb3d4e1f029bdf5d92dfdf261536f59df1b13d4b7b95f58f9fc4e";
const GOLDEN_MODULE: &str =
    "sha256:62e388f1fafa3ecd281daec31cede82a31439b88e4cb2c4a93d71ed9b5a2e6a6";

#[test]
fn every_bit_flip_is_detected() {
    let bytes = encode(&everything("x"));
    let limits = Limits::default();
    for at in 0..bytes.len() {
        for bit in 0..8 {
            let mut bad = bytes.clone();
            bad[at] ^= 1 << bit;
            assert!(decode(&bad, &limits).is_err(), "byte {at} bit {bit}");
        }
    }
}

#[test]
fn every_truncation_is_detected() {
    let bytes = encode(&everything("x"));
    for len in 0..bytes.len() {
        assert!(decode(&bytes[..len], &Limits::default()).is_err(), "length {len}");
    }
    let mut longer = bytes;
    longer.extend_from_slice(&[0; 8]);
    assert!(decode(&longer, &Limits::default()).is_err());
}

/// Rewrites one section's bytes and count and repairs all digests, as an
/// attacker would.
fn forge(module: &Module, target: u32, edit: impl Fn(&mut Vec<u8>, &mut usize)) -> Vec<u8> {
    let bytes = encode(module);
    let mut sections = Vec::new();
    for at in 0..encode::section::REQUIRED.len() {
        let entry = &bytes[encode::HEADER_LEN + at * encode::ENTRY_LEN..];
        let word = |at: usize| u64::from_le_bytes(entry[at..at + 8].try_into().unwrap()) as usize;
        let kind = u32::from_le_bytes(entry[..4].try_into().unwrap());
        let (start, len, mut count) = (word(8), word(16), word(24));
        let mut content = bytes[start..start + len].to_vec();
        if kind == target {
            edit(&mut content, &mut count);
        }
        sections.push((kind, count, content));
    }
    encode::assemble(&sections)
}

fn forged_error(target: u32, edit: impl Fn(&mut Vec<u8>, &mut usize)) -> IrError {
    let bytes = forge(&everything("x"), target, edit);
    decode(&bytes, &Limits::default()).unwrap_err()
}

#[test]
fn consistent_forgeries_are_detected() {
    use crate::encode::section;
    assert_eq!(forge(&everything("x"), 0, |_, _| {}), encode(&everything("x")));

    // An unused string at the end.
    let error = forged_error(section::STRINGS, |bytes, count| {
        bytes.extend_from_slice(&[1, 0, 0, 0, b'~']);
        *count += 1;
    });
    assert_eq!(error, IrError::NotCanonical { what: "table order" });
    // The first string again.
    let error = forged_error(section::STRINGS, |bytes, count| {
        bytes.extend_from_slice(&[1, 0, 0, 0, b'P']);
        *count += 1;
    });
    assert_eq!(error, IrError::NotCanonical { what: "duplicate string" });
    // A term that refers to itself.
    let error = forged_error(section::EXPRS, |bytes, count| {
        bytes.push(layout::tag::APP);
        let own = u32::try_from(*count).unwrap();
        bytes.extend_from_slice(&own.to_le_bytes());
        bytes.extend_from_slice(&own.to_le_bytes());
        *count += 1;
    });
    assert!(matches!(error, IrError::BadReference { what: "term", .. }), "{error}");
    // Counts that disagree with the bytes, in both directions.
    for kind in section::REQUIRED {
        for change in [1, usize::MAX] {
            let error = forged_error(kind, |_, count| *count = count.wrapping_add(change));
            assert!(matches!(error, IrError::Malformed { .. }), "section {kind}: {error}");
        }
    }
    let error = forged_error(section::EXPRS, |_, count| *count = usize::MAX);
    assert!(matches!(error, IrError::Limit { what: "terms", .. }), "{error}");
    // An index entry that points elsewhere.
    let error = forged_error(section::INDEX, |bytes, _| bytes[4] ^= 1);
    assert!(matches!(error, IrError::Malformed { what: "constant index", .. }), "{error}");
}

#[test]
fn sections_follow_the_reader_rules() {
    let module = everything("x");
    let extra = OptionalSection { kind: 0x1234, bytes: b"later version".to_vec() };
    let read = decode(&encode_with(&module, std::slice::from_ref(&extra)), &Limits::default());
    assert_eq!(read.unwrap(), Container { module: module.clone(), optional: vec![extra] });

    let mut sections = vec![(encode::section::META, 1, vec![])];
    sections.push((42, 1, vec![]));
    let error = decode(&encode::assemble(&sections), &Limits::default()).unwrap_err();
    assert_eq!(error, IrError::UnknownSection { kind: 42 });

    let error = decode(b"{\"meta\":{}}", &Limits::default()).unwrap_err();
    assert_eq!(error, IrError::NotAContainer);
    let mut newer = encode(&module);
    newer[8] = 1;
    let error = decode(&newer, &Limits::default()).unwrap_err();
    assert!(matches!(error, IrError::UnsupportedVersion { what: "ABI version", .. }));
}

#[test]
fn canonical_form_does_not_depend_on_construction_order() {
    let build = |noise: bool| {
        let mut b = builder();
        if noise {
            let unused = b.string("unused").unwrap();
            b.expr(Expr::StrLit(unused)).unwrap();
            name(&mut b, "q");
            b.expr(Expr::BVar(0)).unwrap();
        }
        let prop = prop(&mut b);
        axiom(&mut b, "p", prop).unwrap();
        axiom(&mut b, "q", prop).unwrap();
        b.finish(meta())
    };
    assert_eq!(encode(&build(true)), encode(&build(false)));
}

#[test]
fn builder_rejects_bad_declarations() {
    let mut b = builder();
    let prop = prop(&mut b);
    let open = b.expr(Expr::BVar(0)).unwrap();
    assert!(matches!(axiom(&mut b, "open", open), Err(IrError::OpenTerm { .. })));

    let missing = constant(&mut b, "missing");
    let error = axiom(&mut b, "user", missing).unwrap_err();
    let expected = IrError::UnknownConstant { decl: "user".into(), constant: "missing".into() };
    assert_eq!(error, expected);

    axiom(&mut b, "p", prop).unwrap();
    let error = axiom(&mut b, "p", prop).unwrap_err();
    assert_eq!(error, IrError::DuplicateConstant { constant: "p".into() });

    // A safe definition may not mention itself.
    let mut b = builder();
    let ty = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let head = head(&mut b, "loop", ty);
    let value = constant(&mut b, "loop");
    let (hints, all) = (Hints::Opaque, Box::new([]));
    let decl = Decl::Definition { head, value, hints, safety: Safety::Safe, all };
    assert!(matches!(b.add_decl(decl), Err(IrError::UnknownConstant { .. })));

    let mut b = builder();
    for digits in ["", "01", "-1", "1e3", "\u{0661}"] {
        let digits = b.string(digits).unwrap();
        assert!(matches!(b.expr(Expr::NatLit(digits)), Err(IrError::Invalid { .. })));
    }
    assert!(matches!(b.expr(Expr::BVar(u32::MAX)), Err(IrError::Invalid { .. })));
    assert!(matches!(b.expr(Expr::App(ExprId(5), ExprId(5))), Err(IrError::BadReference { .. })));
}

#[test]
fn limits_are_enforced() {
    let bytes = encode(&everything("x"));
    let default = Limits::default();
    let tight = [
        Limits { container_bytes: 100, ..default.clone() },
        Limits { string_bytes: 10, ..default.clone() },
        Limits { symbols: 3, ..default.clone() },
        Limits { exprs: 3, ..default.clone() },
        Limits { decls: 3, ..default.clone() },
        Limits { list_len: 0, ..default.clone() },
    ];
    for limits in tight {
        let error = decode(&bytes, &limits).unwrap_err();
        assert!(matches!(error, IrError::Limit { .. }), "{limits:?}: {error}");
    }
    let limits = Limits { closure_work: 3, ..default };
    let error = ModuleDigests::compute(&everything("x"), &limits).unwrap_err();
    assert!(matches!(error, IrError::Limit { what: "closure work", .. }));
}

#[test]
fn deep_terms_need_no_deep_stack() {
    let mut b = builder();
    let prop = prop(&mut b);
    let mut term = prop;
    let mut level = LevelId::ZERO;
    let mut long = NameId::ANONYMOUS;
    let part = b.string("n").unwrap();
    for _ in 0..200_000 {
        term = b.expr(Expr::App(term, prop)).unwrap();
        level = b.level(Level::Succ(level)).unwrap();
        long = b.name(Name::Str(long, part)).unwrap();
    }
    let sort = b.expr(Expr::Sort(level)).unwrap();
    let term = b.expr(Expr::App(term, sort)).unwrap();
    let head = Head { name: long, level_params: Box::new([]), ty: term };
    b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
    let module = b.finish(meta());
    digests(&module);
    let read = decode(&encode(&module), &Limits::default()).unwrap();
    assert_eq!(read.module, module);
}

#[test]
fn digests_separate_presentation_from_meaning() {
    let (left, right) = (everything("x"), everything("y"));
    let (l, r) = (digests(&left), digests(&right));
    let id = left.name_index().find("T.id").unwrap();
    assert_ne!(l.decl(id).exact, r.decl(id).exact);
    assert_eq!(l.decl(id).semantic, r.decl(id).semantic);
    // `T.thm` itself is unchanged, but it depends on `T.id`.
    let thm = left.name_index().find("T.thm").unwrap();
    assert_eq!(l.decl(thm).exact, r.decl(thm).exact);
    assert_ne!(l.decl(thm).closure, r.decl(thm).closure);
    assert_eq!(l.decl(thm).semantic_closure, r.decl(thm).semantic_closure);
    assert_ne!(l.module(), r.module());
}

#[test]
fn closures_follow_dependencies() {
    let build = |swap: bool| {
        let mut b = builder();
        let prop = prop(&mut b);
        let other = pi(&mut b, "x", prop, prop);
        axiom(&mut b, "P", if swap { other } else { prop }).unwrap();
        let p = constant(&mut b, "P");
        axiom(&mut b, "user", p).unwrap();
        axiom(&mut b, "unrelated", prop).unwrap();
        b.finish(meta())
    };
    let (left, right) = (build(false), build(true));
    let (l, r) = (digests(&left), digests(&right));
    let find = |path| left.name_index().find(path).unwrap();
    let user = find("user");
    assert_eq!(l.decl(user).semantic, r.decl(user).semantic);
    assert_ne!(l.decl(user).semantic_closure, r.decl(user).semantic_closure);
    assert_eq!(l.decl(find("unrelated")), r.decl(find("unrelated")));
    assert_eq!(l.deps(user), [find("P")]);
    assert_eq!(l.axioms(user), [find("P"), user]);
}

#[test]
fn names_are_displayed_without_ambiguity() {
    let mut b = builder();
    let prop = prop(&mut b);
    let mut add = |prefix: NameId, part: &str| {
        let part = b.string(part).unwrap();
        let name = b.name(Name::Str(prefix, part)).unwrap();
        let head = Head { name, level_params: Box::new([]), ty: prop };
        b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
        name
    };
    let nat = add(NameId::ANONYMOUS, "Nat");
    let ids = [
        add(nat, "add"),
        add(NameId::ANONYMOUS, "Nat.add"),
        add(nat, "1"),
        add(nat, "»\n"),
        add(nat, "\\u{a}"),
        add(nat, ""),
    ];
    let one = b.name(Name::Num(nat, 1)).unwrap();
    let head = Head { name: one, level_params: Box::new([]), ty: prop };
    b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
    let module = b.finish(meta());
    let index = module.name_index();
    let mut shown = Vec::new();
    for id in module.decl_ids() {
        let text = module.display_name(module.decl(id).name());
        assert_eq!(index.find(&text), Some(id), "{text}");
        shown.push(text);
    }
    assert_eq!(shown[1..4], ["Nat.add", "«Nat.add»", "Nat.«1»"]);
    assert_eq!(shown.len(), ids.len() + 2);
    shown.sort();
    shown.dedup();
    assert_eq!(shown.len(), ids.len() + 2);
    for absent in
        ["", ".", "Nat.", "Nat.sub", "add", "«Nat", "Nat.add.", "Nat«add»", "Nat.01", "Nat.+1"]
    {
        assert_eq!(index.find(absent), None, "{absent}");
    }
}

#[test]
fn digest_text_is_strict() {
    let digest = sha256(b"");
    let text = digest.to_string();
    assert_eq!(text.parse::<Digest>().unwrap(), digest);
    assert!(text.to_uppercase().parse::<Digest>().is_err());
    assert!(text[7..].parse::<Digest>().is_err());
    assert!(text[..70].parse::<Digest>().is_err());
}
