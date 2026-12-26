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

/// The file was written when ABI 1.0 was frozen and has every kind of node and
/// declaration of IR 1.0. If this fails, existing containers no longer work.
#[test]
fn abi_1_0_stays_readable() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/abi/1.0/every-kind.llvtp");
    let recorded = std::fs::read(path).unwrap();
    let module = decode(&recorded, &Limits::default()).unwrap().module;
    assert_eq!(module, everything("x"));
    assert_eq!(encode(&module), recorded);
}

/// These values are frozen since ABI 1.0.
#[test]
fn format_is_pinned() {
    let module = everything("x");
    let found = (sha256(&encode(&module)).to_string(), digests(&module).module().to_string());
    let expected = (GOLDEN_CONTAINER.to_owned(), GOLDEN_MODULE.to_owned());
    assert_eq!(found, expected);
}

const GOLDEN_CONTAINER: &str =
    "sha256:db083c14599621d4a60d315fcedccbaec92e48d98ef882300909e2a9ab8a5d58";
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
            // There are no imports, so one less is a very large number.
            let limit = kind == section::IMPORTS && change != 1;
            let expected = if limit {
                matches!(error, IrError::Limit { .. })
            } else {
                matches!(error, IrError::Malformed { .. })
            };
            assert!(expected, "section {kind}: {error}");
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
    // Offsets of the major and minor versions of ABI and IR.
    for (at, what) in
        [(8, "ABI version"), (10, "ABI version"), (12, "IR version"), (14, "IR version")]
    {
        let mut newer = encode(&module);
        newer[at] += 1;
        let error = decode(&newer, &Limits::default()).unwrap_err();
        assert!(matches!(error, IrError::UnsupportedVersion { what: found, .. } if found == what));
    }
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
fn failed_declarations_leave_no_trace() {
    let mut b = builder();
    let prop = prop(&mut b);
    let missing = constant(&mut b, "missing");
    for _ in 0..3 {
        let error = axiom(&mut b, "user", missing).unwrap_err();
        assert!(matches!(error, IrError::UnknownConstant { .. }), "{error}");
    }
    // The constructor exists already, which is noticed after the type was entered.
    axiom(&mut b, "T.mk", prop).unwrap();
    let (ty, ctor) = (head(&mut b, "T", prop), head(&mut b, "T.mk", prop));
    let block = |ty: Head, ctor: Head| InductiveBlock {
        types: Box::new([InductiveType {
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            is_unsafe: false,
            all: Box::new([ty.name]),
            ctors: Box::new([ctor.name]),
            head: ty.clone(),
        }]),
        ctors: Box::new([Constructor {
            head: ctor,
            inductive: ty.name,
            index: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }]),
        recursors: Box::new([]),
    };
    for _ in 0..2 {
        let decl = Decl::Inductive(Box::new(block(ty.clone(), ctor.clone())));
        let error = b.add_decl(decl).unwrap_err();
        assert_eq!(error, IrError::DuplicateConstant { constant: "T.mk".into() });
        let of_type = constant(&mut b, "T");
        let error = axiom(&mut b, "of_type", of_type).unwrap_err();
        assert!(matches!(error, IrError::UnknownConstant { .. }), "{error}");
    }

    // Now with everything that was missing.
    for name in ["missing", "T"] {
        axiom(&mut b, name, prop).unwrap();
    }
    axiom(&mut b, "user", missing).unwrap();
    let of_type = constant(&mut b, "T");
    axiom(&mut b, "of_type", of_type).unwrap();
    let module = b.finish(meta());
    assert_eq!(module.decl_ids().count(), 5);
    digests(&module);
    assert_eq!(decode(&encode(&module), &Limits::default()).unwrap().module, module);
}

#[test]
fn only_readable_containers_are_written() {
    let module = everything("x");
    let bytes = encode(&module);
    let limits = |bytes: usize| Limits { container_bytes: bytes as u64, ..Limits::default() };
    let library = Library::new();
    assert_eq!(encode_within(&module, &library, &limits(bytes.len())).unwrap(), bytes);
    let error = encode_within(&module, &library, &limits(bytes.len() - 1)).unwrap_err();
    assert!(matches!(error, IrError::Limit { .. }), "{error}");
    assert_eq!(decode(&bytes, &limits(bytes.len() - 1)).unwrap_err(), error);

    // The same for memory. A reader has the container and the module in it, and
    // then the module and the library.
    let mut linked = Library::new();
    link(&mut linked, &module).unwrap();
    let limits = |memory: u64| Limits { memory, ..Limits::default() };
    let mut written = 0;
    for memory in (1000..40_000).step_by(100) {
        if let Ok(bytes) = encode_within(&module, &linked, &limits(memory)) {
            let read = decode(&bytes, &limits(memory)).unwrap().module;
            assert!(linked.memory() + read.memory() <= memory);
            written += 1;
        }
    }
    assert!((1..390).contains(&written), "{written}");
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
        Limits { memory: 5000, ..default.clone() },
    ];
    for limits in tight {
        let error = decode(&bytes, &limits).unwrap_err();
        assert!(matches!(error, IrError::Limit { .. }), "{limits:?}: {error}");
    }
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
    assert_eq!(l.deps(user), [Dep::Local(find("P"))]);
    let mut library = Library::new();
    let first = library.link(&left, &l, &Limits::default()).unwrap();
    let [p, user] = [find("P"), user].map(|id| first.offset(id));
    assert_eq!(library.axioms(user), [p, user]);
    assert_eq!(library.digest(0), l.module());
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

/// `P : Prop`, `p : P` and an unused `Q : Prop`.
fn base(p_is_arrow: bool) -> Module {
    let mut b = builder();
    let prop = prop(&mut b);
    let arrow = pi(&mut b, "x", prop, prop);
    axiom(&mut b, "P", if p_is_arrow { arrow } else { prop }).unwrap();
    let p = constant(&mut b, "P");
    axiom(&mut b, "p", p).unwrap();
    axiom(&mut b, "Q", prop).unwrap();
    b.finish(meta())
}

fn add_users(b: &mut ModuleBuilder) {
    let p = constant(b, "P");
    let proof = constant(b, "p");
    let head = head(b, "again", p);
    b.add_decl(Decl::Theorem { head, value: proof, all: Box::new([]) }).unwrap();
    let ty = pi(b, "x", p, p);
    axiom(b, "f", ty).unwrap();
}

/// A module that uses `P` and `p` from another one. `Q` is imported without
/// being used.
fn user(of: &Module) -> Module {
    let digests = digests(of);
    let mut b = builder();
    for path in ["Q", "p", "P"] {
        let id = of.name_index().find(path).unwrap();
        let DeclDigests { closure, semantic_closure, .. } = *digests.decl(id);
        let key = DeclKey { name: *digests.name(of.decl(id).name()), closure, semantic_closure };
        let name = name(&mut b, path);
        b.import(name, &key).unwrap();
        let error = b.import(name, &key).unwrap_err();
        assert!(matches!(error, IrError::DuplicateConstant { .. }), "{error}");
    }
    add_users(&mut b);
    b.finish(meta())
}

fn link(library: &mut Library, module: &Module) -> Result<LinkedId, IrError> {
    library.link(module, &digests(module), &Limits::default())
}

#[test]
fn division_into_modules_does_not_change_digests() {
    let base = base(false);
    let split = user(&base);
    assert_eq!(split.imports().len(), 2);
    let whole = {
        let mut b = builder();
        let prop = prop(&mut b);
        axiom(&mut b, "P", prop).unwrap();
        let p = constant(&mut b, "P");
        axiom(&mut b, "p", p).unwrap();
        axiom(&mut b, "Q", prop).unwrap();
        add_users(&mut b);
        b.finish(meta())
    };
    let (one, two) = (digests(&whole), digests(&split));
    for path in ["again", "f"] {
        let find = |module: &Module| module.name_index().find(path).unwrap();
        assert_eq!(one.decl(find(&whole)), two.decl(find(&split)), "{path}");
    }
    let mut library = Library::new();
    link(&mut library, &base).unwrap();
    let first = link(&mut library, &split).unwrap();
    assert_eq!(library.digest(0), one.module());
    assert_eq!(library.digest(base.decls().len()), two.module());

    let mut single = Library::new();
    link(&mut single, &whole).unwrap();
    let again = first.offset(split.name_index().find("again").unwrap());
    assert_eq!(library.axioms(again), single.axioms(again));
    assert_eq!(library.axioms(again).len(), 2);
}

#[test]
fn modules_link_only_to_what_they_were_made_for() {
    let (good, bad) = (base(false), base(true));
    let split = user(&good);

    let mut library = Library::new();
    let error = link(&mut library, &split).unwrap_err();
    assert_eq!(error, IrError::MissingImport { constant: "P".into() });
    link(&mut library, &bad).unwrap();
    let before = library.digest(0);
    // `p` has the same declaration in both, but rests on another `P`.
    for constant in ["P", "p"] {
        let error = link(&mut library, &split).unwrap_err();
        assert_eq!(error, IrError::ImportMismatch { constant: "P".into() }, "{constant}");
    }
    assert_eq!((library.len(), library.digest(0)), (3, before));

    let mut library = Library::new();
    link(&mut library, &good).unwrap();
    let error = link(&mut library, &good).unwrap_err();
    assert_eq!(error, IrError::DuplicateConstant { constant: "P".into() });
    let mark = library.mark();
    link(&mut library, &split).unwrap();
    library.rollback(mark.clone());
    link(&mut library, &split).unwrap();
    assert_eq!((library.len(), library.constant_count(), library.missing()), (5, 5, 0));

    let mut other = split.clone();
    other.meta.theory_revision += 1;
    library.rollback(mark);
    let error = link(&mut library, &other).unwrap_err();
    assert!(matches!(error, IrError::MixedTheories { .. }), "{error}");

    let mut open = Library::open();
    let mark = open.mark();
    link(&mut open, &split).unwrap();
    assert_eq!(open.missing(), 2);
    open.rollback(mark);
    assert_eq!((open.missing(), open.digest(0)), (0, Library::new().digest(0)));

    // A module without declarations still decides about the theory.
    let mut empty = Library::new();
    link(&mut empty, &builder().finish(meta())).unwrap();
    let (mark, digest) = (empty.mark(), empty.digest(0));
    link(&mut empty, &good).unwrap();
    empty.rollback(mark);
    assert_eq!(empty.digest(0), digest);
    let error = link(&mut empty, &other).unwrap_err();
    assert!(matches!(error, IrError::MixedTheories { .. }), "{error}");
    // An open library still notices what contradicts it.
    let mut open = Library::open();
    link(&mut open, &bad).unwrap();
    assert!(matches!(link(&mut open, &split), Err(IrError::ImportMismatch { .. })));
}

/// A module cannot attribute a constant to a declaration that does not
/// introduce it, or hide that it uses something of the same name.
#[test]
fn imports_must_name_the_right_declaration() {
    let base = base(false);
    let digests = digests(&base);
    let key = |path: &str| {
        let id = base.name_index().find(path).unwrap();
        let DeclDigests { closure, semantic_closure, .. } = *digests.decl(id);
        DeclKey { name: *digests.name(base.decl(id).name()), closure, semantic_closure }
    };
    let attempt = |constant_path: &str, key: DeclKey| {
        let mut b = builder();
        let id = name(&mut b, constant_path);
        b.import(id, &key).unwrap();
        let ty = constant(&mut b, constant_path);
        axiom(&mut b, "new", ty).unwrap();
        let mut library = Library::new();
        link(&mut library, &base).unwrap();
        link(&mut library, &b.finish(meta())).unwrap_err()
    };
    let mismatch = |constant: &str| IrError::ImportMismatch { constant: constant.into() };
    // `Q` passed off as `P`, a constant that does not exist, and a false claim
    // about only one of the two closures.
    assert_eq!(attempt("Q", key("P")), mismatch("Q"));
    assert_eq!(attempt("R", key("P")), mismatch("R"));
    for field in 0..2 {
        let mut claim = key("P");
        let other = key("p");
        if field == 0 {
            claim.closure = other.closure;
        } else {
            claim.semantic_closure = other.semantic_closure;
        }
        assert_eq!(attempt("P", claim), mismatch("P"));
    }

    // One declaration cannot have two contents, or be both here and elsewhere.
    let mut b = builder();
    let (p, q) = (name(&mut b, "P"), name(&mut b, "Q"));
    b.import(p, &key("P")).unwrap();
    let error = b.import(q, &DeclKey { closure: key("Q").closure, ..key("P") }).unwrap_err();
    assert_eq!(error, mismatch("Q"));
    let prop = prop(&mut b);
    let error = axiom(&mut b, "P", prop).unwrap_err();
    assert_eq!(error, IrError::DuplicateConstant { constant: "P".into() });
}

#[test]
fn the_list_limit_applies_to_the_names_actually_imported() {
    let base = everything("x");
    let mut library = Library::new();
    let first = link(&mut library, &base).unwrap();
    let key = *library.key(first.offset(base.name_index().find("Unit").unwrap()));
    let exact = Limits { list_len: 2, ..Limits::default() };
    let mut b = ModuleBuilder::new(exact.clone());
    for path in ["Unit", "Unit.star", "Unit.rec"] {
        let name = name(&mut b, path);
        b.import(name, &key).unwrap();
    }
    let unit = constant(&mut b, "Unit");
    let star = constant(&mut b, "Unit.star");
    let ty = pi(&mut b, "x", unit, star);
    axiom(&mut b, "useTwo", ty).unwrap();
    let module = b.finish(meta());
    assert_eq!(module.imports()[0].constants.len(), 2);
    let small = Limits { list_len: 1, ..exact.clone() };
    let error = IrError::Limit { what: "list length", limit: 1 };
    let digests = digests(&module);
    assert_eq!(library.link(&module, &digests, &small).unwrap_err(), error);
    library.link(&module, &digests, &exact).unwrap();
    assert_eq!(encode_within(&module, &library, &small).unwrap_err(), error);
    let bytes = encode_within(&module, &library, &exact).unwrap();
    assert_eq!(decode(&bytes, &small).unwrap_err(), error);
    assert_eq!(decode(&bytes, &exact).unwrap().module, module);
}

#[test]
fn imports_are_stored_in_canonical_form() {
    let base = base(false);
    let module = user(&base);
    let bytes = encode(&module);
    assert_eq!(decode(&bytes, &Limits::default()).unwrap().module, module);
    assert_eq!(sha256(&bytes).to_string(), GOLDEN_IMPORTS);
    for at in 0..bytes.len() {
        let mut bad = bytes.clone();
        bad[at] ^= 0x10;
        assert!(decode(&bad, &Limits::default()).is_err(), "byte {at}");
    }

    let entry = 3 * 32 + 4 + 4;
    let edited = |edit: &dyn Fn(&mut Vec<u8>, &mut usize)| {
        let bytes = forge(&module, encode::section::IMPORTS, edit);
        decode(&bytes, &Limits::default()).unwrap_err()
    };
    let order = IrError::NotCanonical { what: "table order" };
    // Imports in another order.
    assert_eq!(edited(&|bytes, _| bytes.rotate_left(entry)), order);
    // An import without constants, and one that no term uses.
    let unused = |constants: &[u32]| {
        let mut extra = vec![7; 3 * 32];
        extra.extend_from_slice(&u32::try_from(constants.len()).unwrap().to_le_bytes());
        constants.iter().for_each(|id| extra.extend_from_slice(&id.to_le_bytes()));
        edited(&|bytes, count| {
            bytes.extend_from_slice(&extra);
            *count += 1;
        })
    };
    assert_eq!(unused(&[]), order);
    let x = module.names().len() as u32 - 1;
    assert!(matches!(
        unused(&[x]),
        IrError::NotCanonical { .. } | IrError::DuplicateConstant { .. }
    ));
    // Leaving one out makes its constant unknown.
    let error = edited(&|bytes, count| {
        bytes.truncate(bytes.len() - entry);
        *count -= 1;
    });
    assert!(matches!(error, IrError::UnknownConstant { .. }), "{error}");
}

const GOLDEN_IMPORTS: &str =
    "sha256:5e044e94ef9f88333ae9e245fdbeae984f3c3152063e97b8a6e62cc0bab45541";

#[test]
fn containers_can_follow_each_other() {
    let base = base(false);
    let modules = [user(&base), base];
    let [second, first] = &modules;
    let parts = [encode(first), encode(second)];
    let bytes = parts.concat();
    let read = |bytes: &[u8]| {
        let mut containers = Containers::new(bytes, Limits::default());
        let mut modules = Vec::new();
        loop {
            match containers.read_next() {
                Ok(Some(container)) => modules.push(container.module),
                Ok(None) => return Ok(modules),
                Err(ReadError::Ir(error)) => return Err(error),
                Err(ReadError::Io(error)) => panic!("{error}"),
            }
        }
    };
    assert_eq!(read(&bytes).unwrap(), [first.clone(), second.clone()]);
    for len in 0..bytes.len() {
        let whole = len == 0 || len == parts[0].len();
        assert_eq!(read(&bytes[..len]).is_ok(), whole, "length {len}");
    }
    assert!(read(&[&bytes[..], &[0; 8]].concat()).is_err());

    // A header that announces more than there is or than is allowed.
    let mut long = parts[0].clone();
    long[31] = 0x40;
    assert!(matches!(read(&long), Err(IrError::Limit { .. })));
    let mut long = parts[0].clone();
    long[27] = 0x10;
    assert!(matches!(read(&long), Err(IrError::Malformed { what: "file length", .. })));
}

/// A term does not depend on what else was built, or on the order.
#[test]
fn single_terms_are_canonical() {
    let build = |unrelated: bool| {
        let mut b = builder();
        if unrelated {
            let other = constant(&mut b, "Other");
            lam(&mut b, "unused", other, other);
        }
        let p = constant(&mut b, "P");
        let x = b.expr(Expr::BVar(0)).unwrap();
        let id = lam(&mut b, "x", p, x);
        let proof = constant(&mut b, "p");
        let term = b.expr(Expr::App(id, proof)).unwrap();
        b.finish_term(meta(), term).unwrap()
    };
    let term = build(true);
    assert_eq!(term, build(false));
    let tables = term.tables();
    assert!(matches!(tables.expr(term.root()), Expr::App(..)));
    let constants = term.constants().into_iter().map(|name| tables.display_name(name));
    let mut constants: Vec<String> = constants.collect();
    constants.sort_unstable();
    assert_eq!(constants, ["P", "p"]);
    assert!(term.level_params().is_empty() && tables.decls().is_empty());
}

#[test]
fn single_terms_have_no_unbound_variables() {
    let mut b = builder();
    let p = constant(&mut b, "P");
    let outer = b.expr(Expr::BVar(1)).unwrap();
    let open = lam(&mut b, "x", p, outer);
    let error = b.finish_term(meta(), open).unwrap_err();
    assert!(matches!(error, IrError::Invalid { what: "term", .. }), "{error}");
}

/// Many declarations can share a large term. Those parts of it that mention
/// nothing are not looked at again for each.
#[test]
fn dependencies_in_shared_terms_are_found_once() {
    let mut b = builder();
    let prop = prop(&mut b);
    axiom(&mut b, "P", prop).unwrap();
    axiom(&mut b, "Q", prop).unwrap();
    let mut chain = constant(&mut b, "P");
    for _ in 0..1000 {
        chain = pi(&mut b, "x", prop, chain);
    }
    for at in 0..1000 {
        axiom(&mut b, &format!("a{at}"), chain).unwrap();
    }
    let module = b.finish(meta());
    let limits = Limits { extra_work: 0, ..Limits::default() };
    let digests = ModuleDigests::compute(&module, &limits).unwrap();
    let find = |path: &str| module.name_index().find(path).unwrap();
    assert_eq!(digests.deps(find("a7")), [Dep::Local(find("P"))]);
}

/// The quick way finds the same as looking at every term.
#[test]
fn dependencies_are_complete() {
    let mut random = 1_u64;
    let mut next = |below: usize| {
        random = random.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (random >> 33) as usize % below
    };
    let mut b = builder();
    let prop = prop(&mut b);
    let zero = b.expr(Expr::BVar(0)).unwrap();
    let mut terms = vec![prop];
    for at in 0..300 {
        for _ in 0..next(20) {
            let [one, other] = [(); 2].map(|()| terms[terms.len() - 1 - next(terms.len().min(9))]);
            terms.push(match next(4) {
                0 => lam(&mut b, "x", one, other),
                1 => lam(&mut b, "x", one, zero),
                2 if at > 0 => {
                    let type_name = name(&mut b, &format!("a{}", next(at)));
                    b.expr(Expr::Proj { type_name, index: 0, value: one }).unwrap()
                }
                _ => b.expr(Expr::App(one, other)).unwrap(),
            });
        }
        axiom(&mut b, &format!("a{at}"), terms[terms.len() - 1]).unwrap();
        terms.push(constant(&mut b, &format!("a{}", next(at + 1))));
    }
    let module = b.finish(meta());
    let digests = digests(&module);
    let mut total = 0;
    for id in module.decl_ids() {
        let mut expected = std::collections::BTreeSet::new();
        let mut seen = std::collections::HashSet::new();
        let mut open = module.decl(id).roots();
        while let Some(term) = open.pop() {
            if !seen.insert(term) {
                continue;
            }
            let expr = module.expr(term);
            if let Expr::Const(name, _) | Expr::Proj { type_name: name, .. } = expr {
                expected.insert(Dep::Local(module.constants[&name]));
            }
            module.tables.for_each_child(expr, |child| open.push(child));
        }
        assert!(digests.deps(id).iter().eq(&expected), "{id:?}");
        total += expected.len();
    }
    assert!(total > 1000, "{total}");
}

/// `count` axioms, and definitions that each depend on one more of them.
fn growing_sets(count: usize) -> Module {
    let mut b = builder();
    let mut value = prop(&mut b);
    for at in 0..count {
        axiom(&mut b, &format!("a{at}"), value).unwrap();
        value = constant(&mut b, &format!("a{at}"));
    }
    b.finish(meta())
}

#[test]
fn sets_of_axioms_count_as_memory() {
    let module = growing_sets(2000);
    let mut library = Library::new();
    link(&mut library, &module).unwrap();
    // Each set has all axioms so far.
    let last = library.find(digests(&module).name(module.decls()[1999].name())).unwrap();
    assert_eq!(library.axioms(last).len(), 2000);
    assert!(library.memory() > 2000 * 1000 * 4);
    let limits = Limits { memory: 4 << 20, ..Limits::default() };
    let error = Library::new().link(&module, &digests(&module), &limits).unwrap_err();
    assert_eq!(error, IrError::Limit { what: "memory", limit: 4 << 20 });
}

#[test]
fn joining_axiom_sets_alone_can_use_up_the_work_budget() {
    let module = growing_sets(2000);
    let limits = Limits { extra_work: 0, ..Limits::default() };
    let digests = ModuleDigests::compute(&module, &limits).unwrap();
    // The work before the first union fits.
    crate::limits::work_within(digests.work, module.entries(), &limits).unwrap();
    let mut library = Library::new();
    let error = library.link(&module, &digests, &limits).unwrap_err();
    assert!(matches!(error, IrError::Limit { what: "work", .. }), "{error}");
    assert!(library.is_empty());
    library.link(&module, &digests, &Limits::default()).unwrap();
}

#[test]
fn sharing_equal_axiom_sets_keeps_later_work_predictable() {
    let mut b = builder();
    let prop = prop(&mut b);
    axiom(&mut b, "A", prop).unwrap();
    axiom(&mut b, "B", prop).unwrap();
    let (left, right) = (constant(&mut b, "A"), constant(&mut b, "B"));
    let mut define = |path: &str, ty, body| {
        let head = head(&mut b, path, prop);
        let all = Box::new([head.name]);
        let name = NameId::ANONYMOUS;
        let info = BinderInfo::Default;
        let value = b.expr(Expr::Pi { name, info, ty, body }).unwrap();
        let decl =
            Decl::Definition { head, value, hints: Hints::Regular(1), safety: Safety::Safe, all };
        (b.add_decl(decl).unwrap(), constant(&mut b, path))
    };
    let (x_id, x) = define("X", left, right);
    let (y_id, y) = define("Y", right, left);
    let (z_id, z) = define("Z", x, y);
    // The work fits only if the last declaration sees X and Z as one set.
    let (last, _) = define(&"T".repeat(1400), z, x);
    let limits = Limits { extra_work: 161, ..Limits::default() };
    let module = b.finish(Meta::default());
    let digests = ModuleDigests::compute(&module, &limits).unwrap();
    let mut library = Library::new();
    let first = library.link(&module, &digests, &limits).unwrap();
    let set = |id| library.axioms(first.offset(id));
    assert_eq!(set(x_id), set(y_id));
    assert!(!std::ptr::eq(set(x_id), set(y_id)));
    assert!(std::ptr::eq(set(x_id), set(z_id)));
    assert!(std::ptr::eq(set(x_id), set(last)));
}

/// Otherwise an environment could not be used after a large file was refused.
#[test]
fn rollback_gives_memory_back() {
    let large = growing_sets(1000);
    for first in [Library::new(), {
        let mut library = Library::new();
        link(&mut library, &base(false)).unwrap();
        library
    }] {
        let mut library = first;
        let (mark, before) = (library.mark(), library.memory());
        link(&mut library, &large).unwrap();
        assert!(library.memory() > before + 1000 * 100);
        library.rollback(mark);
        assert_eq!(library.memory(), before);
        link(&mut library, &large).unwrap();
    }
}

/// Whoever made a file must not be able to choose what a terminal shows about it.
#[test]
fn text_from_files_is_safe_to_show() {
    assert_eq!(printable("Nat.«é ∀»\tx"), "Nat.«é ∀»\tx");
    assert_eq!(printable("e\u{301} \u{2800}x"), "e\u{301} \\u{2800}x");
    assert_eq!(printable("❤\u{fe0f}"), r"❤\u{fe0f}");
    for c in [
        '\u{ad}',
        '\u{34f}',
        '\u{115f}',
        '\u{1160}',
        '\u{17b4}',
        '\u{180e}',
        '\u{200b}',
        '\u{2800}',
        '\u{3164}',
        '\u{fe00}',
        '\u{fe0f}',
        '\u{ffa0}',
        '\u{fff0}',
        '\u{1bca0}',
        '\u{1d17a}',
        '\u{e0100}',
        '\u{e01ef}',
    ] {
        let expected = format!("a{}b", c.escape_unicode());
        assert_eq!(printable(&format!("a{c}b")), expected);
        assert_eq!(printable(&expected), expected);
    }
    assert_eq!(printable("a\u{1b}[2A\r\n\u{202e}b\u{85}"), r"a\u{1b}[2A\u{d}\u{a}\u{202e}b\u{85}");
    let lines = printable_lines("one\naccepted\r\n  two\n\nthree\n");
    assert_eq!(lines, "one\n  accepted\\u{d}\n  two\n\n  three");
    assert_eq!(printable_lines(&lines), lines);
    let (expected, found) = ("a 1".into(), "b\naccepted 1".into());
    let error = IrError::MixedTheories { expected, found };
    assert!(error.to_string().contains(r"theory b\u{a}accepted 1 cannot"), "{error}");
}

/// Axioms whose names share one long string, or one long prefix.
fn long_names(part: &str, depth: usize, count: usize) -> Module {
    let mut b = builder();
    let prop = prop(&mut b);
    let part = b.string(part).unwrap();
    let mut prefix = NameId::ANONYMOUS;
    for _ in 0..depth {
        prefix = b.name(Name::Str(prefix, part)).unwrap();
    }
    for at in 0..count {
        let prefix = b.name(Name::Num(prefix, at as u64)).unwrap();
        let name = b.name(Name::Str(prefix, part)).unwrap();
        let head = Head { name, level_params: Box::new([]), ty: prop };
        b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
    }
    b.finish(meta())
}

#[test]
fn the_length_of_names_is_known_and_limited() {
    for part in ["n", "a b", "«\\\n»", "", "é", "7"] {
        let module = long_names(part, 3, 12);
        let (lengths, _) = crate::module::name_lengths(&module.tables).unwrap();
        for id in module.decl_ids() {
            let name = module.decl(id).name();
            let shown = module.display_name(name);
            assert_eq!(lengths[name.index()] as usize, shown.len(), "{shown}");
            assert_eq!(module.short_name(name), shown);
        }

        let module = long_names(part, 3000, 1);
        let name = module.decl(module.decl_ids().next().unwrap()).name();
        let (full, short) = (module.display_name(name), module.short_name(name));
        assert!(short.starts_with('…') && short.len() < 1100, "{short}");
        assert!(full.ends_with(short.trim_start_matches(['…', '.', '«'])), "{short}");
        assert!(shorten(&full).len() < 1100);
    }
    let long = "x".repeat(1 << 20);
    let module = long_names(&long, 0, 1);
    let error = ModuleDigests::compute(&module, &Limits::default()).unwrap_err();
    assert_eq!(error, IrError::Limit { what: "bytes of a name", limit: 1 << 20 });
    let name = module.decl(module.decl_ids().next().unwrap()).name();
    assert!(module.display_name(name).len() < (1 << 20) + 10);
}

/// A small file can describe a lot of work and a lot of text.
#[test]
fn work_is_limited_by_the_size_of_the_modules() {
    let none = Limits { extra_work: 0, ..Limits::default() };
    let refused = |error: IrError, what: &str| match error {
        IrError::Limit { what: found, .. } => assert_eq!(found, what),
        other => panic!("{other}"),
    };
    ModuleDigests::compute(&everything("x"), &none).unwrap();
    let names = long_names(&"x".repeat(10_000), 0, 100);
    refused(ModuleDigests::compute(&names, &none).unwrap_err(), "work");
    let digests = ModuleDigests::compute(&names, &Limits::default()).unwrap();
    let mut library = Library::new();
    refused(library.link(&names, &digests, &none).unwrap_err(), "work");
    // The names of axioms are in memory several times, but in the file only once.
    let little = Limits { memory: names.memory() + 2_000_000, ..Limits::default() };
    refused(library.link(&names, &digests, &little).unwrap_err(), "memory");
    assert!(library.is_empty());
    library.link(&names, &digests, &Limits::default()).unwrap();

    // Every declaration has a large part that mentions two others in common with the rest.
    let mut b = builder();
    let prop = prop(&mut b);
    axiom(&mut b, "P", prop).unwrap();
    axiom(&mut b, "Q", prop).unwrap();
    let mut chain = constant(&mut b, "P");
    for at in 0..2000 {
        let next = constant(&mut b, if at % 2 == 0 { "Q" } else { "P" });
        chain = pi(&mut b, "x", next, chain);
        axiom(&mut b, &format!("a{at}"), chain).unwrap();
    }
    refused(ModuleDigests::compute(&b.finish(meta()), &none).unwrap_err(), "work");
}

/// The work for many modules is counted together, and taken back with them.
#[test]
fn work_is_counted_over_all_modules() {
    let modules: Vec<Module> = (0..20)
        .map(|at| {
            let mut b = builder();
            let prop = prop(&mut b);
            let string = b.string(&format!("{at}{}", "x".repeat(20_000))).unwrap();
            let name = b.name(Name::Str(NameId::ANONYMOUS, string)).unwrap();
            let head = Head { name, level_params: Box::new([]), ty: prop };
            b.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
            b.finish(meta())
        })
        .collect();
    let limits = Limits { extra_work: 100_000, ..Limits::default() };
    let mut library = Library::new();
    let fill = |library: &mut Library| {
        (modules.iter())
            .take_while(|module| {
                let digests = ModuleDigests::compute(module, &limits).unwrap();
                library.link(module, &digests, &limits).is_ok()
            })
            .count()
    };
    let mark = library.mark();
    let count = fill(&mut library);
    assert!((2..8).contains(&count), "{count}");
    library.rollback(mark);
    assert_eq!(fill(&mut library), count);
}
