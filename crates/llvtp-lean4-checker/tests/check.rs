use std::collections::HashMap;
use std::path::Path;

use llvtp_ir::{
    BinderInfo, Constructor, Decl, Digest, Expr, ExprId, Head, InductiveBlock, InductiveType,
    Level, LevelId, Library, Limits, Module, ModuleBuilder, ModuleDigests, Name, NameId, Recursor,
};
use llvtp_lean4_checker::{Loader, Options, Outcome, Program};
use llvtp_theory::Manifest;
use llvtp4lean::{ImportError, Importer};

fn fixture(name: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    std::fs::read_to_string(dir.join(format!("{name}.ndjson"))).unwrap()
}

fn import(text: &str, terms: usize) -> Result<(Vec<Module>, Library), ImportError> {
    let (manifest, mut library) = (Manifest::lean4(), Library::new());
    let mut importer = Importer::new(&manifest, Limits::default(), terms, text.as_bytes());
    let mut modules = Vec::new();
    while let Some(imported) = importer.next_module(&mut library)? {
        modules.push(imported.module);
    }
    Ok((modules, library))
}

fn program(modules: &[Module]) -> Program {
    let mut loader = Loader::new(1 << 24);
    modules.iter().for_each(|module| loader.add(module).unwrap());
    loader.into()
}

fn check(modules: &[Module], revision: u32) -> Outcome {
    program(modules).check(&Options::new(revision))
}

fn wrong(declaration: &str, reason: &str) -> Outcome {
    Outcome::Wrong { declaration: declaration.into(), reason: reason.into() }
}

/// What Lean 4.36.0 (revision 1) and 4.37.0 (revision 3) say about the same
/// exports. `llvtp-kernel` has a test that asks them.
#[test]
fn answers_are_those_of_lean() {
    let same = "does not have its type";
    let cases = [
        ("core-4.35.0", None, None),
        ("core-4.36.0", None, None),
        ("core-4.37.0", None, None),
        ("rules-4.37.0", None, None),
        ("nested-4.37.0", None, None),
        ("witness-acc-intro", None, None),
        ("witness-acc-theorem", None, Some(("accTheorem", same))),
        ("witness-partial-eta", Some(("partialEta", same)), None),
        ("witness-prop-eta", Some(("propEta", same)), None),
    ];
    for (name, first, third) in cases {
        for terms in [usize::MAX, 1000] {
            let (modules, _) = import(&fixture(name), terms).unwrap();
            for (revision, expected) in [(1, first), (3, third)] {
                let expected = expected.map_or(Outcome::Correct, |(name, why)| wrong(name, why));
                assert_eq!(check(&modules, revision), expected, "{name}, revision {revision}");
            }
        }
    }
}

#[test]
fn limits_give_no_answer() {
    let (modules, _) = import(&fixture("core-4.37.0"), usize::MAX).unwrap();
    let program = program(&modules);
    let usual = Options::new(3);
    let unfinished = |options: &Options| match program.check(options) {
        Outcome::Unfinished { declaration, reason } => (declaration, reason),
        other => panic!("{other:?}"),
    };
    // Revision 2 does not exist.
    let (declaration, reason) = unfinished(&Options { revision: 2, ..usual.clone() });
    assert_eq!(declaration, None);
    assert!(reason.contains("revision 2"), "{reason}");
    for options in [
        // This limit is only looked at after some number of steps, which a
        // thread may not reach if there are several.
        Options { terms: 3, threads: 1, ..usual.clone() },
        Options { timeout: Some(std::time::Duration::ZERO), ..usual.clone() },
    ] {
        assert!(unfinished(&options).0.is_some());
    }
    assert_eq!(program.check(&Options { threads: 1, ..usual }), Outcome::Correct);

    let error = Loader::new(100).add(&modules[0]).unwrap_err();
    assert!(error.to_string().contains("terms"), "{error}");
}

/// Lean adds all four constants of quotients at once, and `Quot.lift` needs `Eq`.
#[test]
fn quotients_need_equality() {
    let core = fixture("core-4.37.0");
    let is_decl = |line: &str| {
        ["axiom", "def", "thm", "opaque", "quot", "inductive"]
            .iter()
            .any(|kind| line.starts_with(&format!("{{\"{kind}\"")))
    };
    let quot = core.lines().position(|line| line.starts_with("{\"quot\"")).unwrap();
    let name = core.lines().find(|line| line.contains(r#""str":{"pre":0,"str":"Eq"}"#)).unwrap();
    let id: String = name.chars().filter(char::is_ascii_digit).collect();
    let id = id.strip_suffix('0').unwrap();
    let mentions = format!("\"induct\":{id},");
    let eq = core.lines().take(quot).find(|line| line.contains(&mentions));
    assert!(eq.is_some());
    let export = |with_eq: bool| -> String {
        (core.lines().take(quot + 1).enumerate())
            .filter(|&(at, line)| !is_decl(line) || at == quot || with_eq && Some(line) == eq)
            .map(|(_, line)| format!("{line}\n"))
            .collect()
    };
    for revision in [1, 3] {
        // In the same module, and in the one before.
        for (terms, count) in [(usize::MAX, 1), (1, 2)] {
            let (modules, _) = import(&export(true), terms).unwrap();
            assert_eq!(modules.len(), count);
            assert_eq!(check(&modules, revision), Outcome::Correct);
        }
        // Quot does not mention Eq, so a library can also have them the other way round.
        let swapped = |text: &str| {
            let (mut modules, _) = import(text, 1).unwrap();
            modules.reverse();
            check(&modules, revision)
        };
        assert_eq!(swapped(&export(true)), Outcome::Correct);

        let expected = wrong("Quot", "needs the usual definition of Eq");
        let (modules, _) = import(&export(false), usize::MAX).unwrap();
        assert_eq!(check(&modules, revision), expected);
        // Leave Eq.refl (75) intact and give Eq a second constructor named
        // refl (77). Check Quot first, before checking Eq's own recursor.
        let original = eq.unwrap();
        let (_, ctors) = original.split_once(r#""ctors":["#).unwrap();
        let (refl, _) = ctors.split_once(r#"],"recs":"#).unwrap();
        let second =
            refl.replace(r#""cidx":0"#, r#""cidx":1"#).replace(r#""name":75"#, r#""name":77"#);
        let two = original
            .replace(refl, &format!("{refl},{second}"))
            .replace(r#""ctors":[75]"#, r#""ctors":[75,77]"#);
        assert_eq!(swapped(&export(true).replace(original, &two)), expected);

        // It is still compared if it comes later. This one has the type of its constructor.
        let types = original.find("\"types\":").unwrap();
        let ty = |text: &str| {
            let start = text.find("\"type\":").unwrap();
            text[start..].split(['}', ',']).next().unwrap().to_owned()
        };
        let changed = original[types..].replace(&ty(&original[types..]), &ty(original));
        let other = export(true).replace(original, &format!("{}{changed}", &original[..types]));
        assert_ne!(other, export(true));
        assert_eq!(swapped(&other), expected);
    }
}

/// Changes one entry at a time in what an export says about inductive types.
#[test]
fn recorded_properties_are_compared() {
    let mut noticed = 0;
    let keys = [
        "numParams",
        "numIndices",
        "numNested",
        "numMotives",
        "numMinors",
        "numFields",
        "nfields",
        "cidx",
        "isRec",
        "isReflexive",
        "k",
    ];
    let sources = ["witness-prop-eta", "witness-acc-intro", "nested-4.37.0"].map(fixture);
    for source in &sources {
        for line in source.lines().filter(|line| line.starts_with("{\"inductive\"")) {
            for key in keys.map(|key| format!("\"{key}\":")) {
                for (at, _) in line.match_indices(&key) {
                    let (before, after) = line.split_at(at + key.len());
                    let (value, rest) = after.split_at(after.find([',', '}']).unwrap());
                    let changed = match value {
                        "true" => "false".to_owned(),
                        "false" => "true".to_owned(),
                        number => (number.parse::<u32>().unwrap() + 1).to_string(),
                    };
                    let changed = source.replace(line, &format!("{before}{changed}{rest}"));
                    let (modules, _) = import(&changed, usize::MAX).unwrap();
                    let outcome = check(&modules, 3);
                    assert!(matches!(outcome, Outcome::Wrong { .. }), "{key} {outcome:?}");
                    noticed += 1;
                }
            }
        }
    }
    assert!(noticed > 400, "{noticed}");
}

/// An inductive type to be written down in a few words. Terms are written like
/// `(-> (List@0 T) T)`: `->` makes function types and `fun` functions, `.S` takes the
/// first field of a structure `S`, numbers are bound variables, counted from the
/// inside, numbers after a `#` and texts after a `"` are literals, and constants have
/// their levels after an `@`.
struct Given<'a> {
    params: u32,
    /// Name and type.
    types: &'a [(&'a str, &'a str)],
    /// Position of its type, name and type.
    ctors: &'a [(usize, &'a str, &'a str)],
    recursors: &'a [(&'a str, &'a str)],
}

struct Writer<'a> {
    builder: ModuleBuilder,
    library: &'a Library,
    digests: HashMap<NameId, Digest>,
}

impl Writer<'_> {
    fn name(&mut self, path: &str) -> NameId {
        let (mut name, mut digest) = (NameId::ANONYMOUS, Digest::anonymous());
        for component in path.split('.') {
            let text = self.builder.string(component).unwrap();
            name = self.builder.name(Name::Str(name, text)).unwrap();
            digest = digest.child(component);
        }
        self.digests.insert(name, digest);
        name
    }

    fn level(&mut self, number: u32) -> LevelId {
        (0..number).fold(LevelId::ZERO, |level, _| self.builder.level(Level::Succ(level)).unwrap())
    }

    fn sort(&mut self, number: u32) -> ExprId {
        let level = self.level(number);
        self.builder.expr(Expr::Sort(level)).unwrap()
    }

    fn atom(&mut self, atom: &str) -> ExprId {
        if let Ok(index) = atom.parse() {
            return self.builder.expr(Expr::BVar(index)).unwrap();
        }
        if let Some(text) = atom.strip_prefix('"') {
            let text = self.builder.string(text).unwrap();
            return self.builder.expr(Expr::StrLit(text)).unwrap();
        }
        if let Some(digits) = atom.strip_prefix('#') {
            let digits = self.builder.string(digits).unwrap();
            return self.builder.expr(Expr::NatLit(digits)).unwrap();
        }
        match atom {
            "Prop" => return self.sort(0),
            "Type" => return self.sort(1),
            "Type1" => return self.sort(2),
            _ => {}
        }
        let (path, levels) = atom.split_once('@').unwrap_or((atom, ""));
        let levels: Vec<LevelId> = (levels.split(',').filter(|level| !level.is_empty()))
            .map(|level| self.level(level.parse().unwrap()))
            .collect();
        let levels = self.builder.levels(&levels).unwrap();
        let name = self.name(path);
        if !self.builder.knows(name)
            && let Some(found) = self.library.find(&self.digests[&name])
        {
            self.builder.import(name, self.library.key(found)).unwrap();
        }
        self.builder.expr(Expr::Const(name, levels)).unwrap()
    }

    fn term(&mut self, text: &str) -> ExprId {
        let text = text.replace('(', " ( ").replace(')', " ) ");
        self.next_term(&mut text.split_whitespace())
    }

    fn next_term<'t>(&mut self, tokens: &mut (impl Iterator<Item = &'t str> + Clone)) -> ExprId {
        match tokens.next().unwrap() {
            "(" => {}
            atom => return self.atom(atom),
        }
        let kind = tokens.clone().next();
        let kind = kind.filter(|token| matches!(*token, "->" | "fun") || token.starts_with('.'));
        if kind.is_some() {
            tokens.next();
        }
        let mut parts = Vec::new();
        while tokens.clone().next() != Some(")") {
            parts.push(self.next_term(tokens));
        }
        tokens.next();
        if let Some(path) = kind.and_then(|kind| kind.strip_prefix('.')) {
            // Makes the structure known.
            self.atom(path);
            let (type_name, value) = (self.name(path), parts[0]);
            return self.builder.expr(Expr::Proj { type_name, index: 0, value }).unwrap();
        }
        let (name, info) = (NameId::ANONYMOUS, BinderInfo::Default);
        let mut add = |expr| self.builder.expr(expr).unwrap();
        let Some(kind) = kind else {
            return parts.into_iter().reduce(|f, x| add(Expr::App(f, x))).unwrap();
        };
        let binders = parts.into_iter().rev();
        let bind = |body, ty| match kind {
            "->" => add(Expr::Pi { name, info, ty, body }),
            _ => add(Expr::Lam { name, info, ty, body }),
        };
        binders.reduce(bind).unwrap()
    }

    fn head(&mut self, name: &str, ty: &str) -> Head {
        Head { name: self.name(name), level_params: Box::new([]), ty: self.term(ty) }
    }
}

/// How many arguments a function type written as above has.
fn arity(ty: &str) -> u32 {
    let Some(parts) = ty.strip_prefix("(-> ") else { return 0 };
    let (mut depth, mut count) = (0, 0);
    for c in parts.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ' ' if depth == 0 => count += 1,
            _ => {}
        }
    }
    count
}

/// Checks an inductive type on top of the examples for all rules and an axiom with a
/// reserved name.
fn judge(given: &Given<'_>) -> Outcome {
    let (mut modules, mut library) = import(&fixture("rules-4.37.0"), usize::MAX).unwrap();
    let mut writer = Writer {
        builder: ModuleBuilder::new(Limits::default()),
        library: &library,
        digests: HashMap::new(),
    };
    let head = writer.head("_nested.a", "Type");
    writer.builder.add_decl(Decl::Axiom { head, is_unsafe: false }).unwrap();
    let axiom = writer.builder.finish(modules[0].meta().clone());
    let digests = ModuleDigests::compute(&axiom, &Limits::default()).unwrap();
    library.link(&axiom, &digests, &Limits::default()).unwrap();
    modules.push(axiom);
    let mut writer = Writer {
        builder: ModuleBuilder::new(Limits::default()),
        library: &library,
        digests: HashMap::new(),
    };
    let all: Box<[NameId]> = given.types.iter().map(|(name, _)| writer.name(name)).collect();
    // The result is one of the types as well.
    let is_rec = given.ctors.iter().any(|(_, _, ty)| {
        let words = ty.split(['(', ' ', ')']);
        words.filter(|word| given.types.iter().any(|(name, _)| name == word)).count() > 1
    });
    let types = (given.types.iter().enumerate())
        .map(|(at, (name, ty))| InductiveType {
            head: writer.head(name, ty),
            num_params: given.params,
            num_indices: arity(ty).saturating_sub(given.params),
            num_nested: 0,
            is_rec,
            is_reflexive: false,
            is_unsafe: false,
            all: all.clone(),
            ctors: (given.ctors.iter().filter(|ctor| ctor.0 == at))
                .map(|(_, name, _)| writer.name(name))
                .collect(),
        })
        .collect();
    let mut index = vec![0; given.types.len()];
    let ctors = (given.ctors.iter())
        .map(|&(of, name, ty)| {
            index[of] += 1;
            Constructor {
                head: writer.head(name, ty),
                inductive: all[of],
                index: index[of] - 1,
                num_params: given.params,
                num_fields: arity(ty).saturating_sub(given.params),
                is_unsafe: false,
            }
        })
        .collect();
    let recursors = (given.recursors.iter())
        .map(|(name, ty)| Recursor {
            head: writer.head(name, ty),
            num_params: given.params,
            num_indices: 0,
            num_motives: 1,
            num_minors: 0,
            k: false,
            is_unsafe: false,
            all: all.clone(),
            rules: Box::new([]),
        })
        .collect();
    let block = InductiveBlock { types, ctors, recursors };
    writer.builder.add_decl(Decl::Inductive(Box::new(block))).unwrap();
    let meta = modules[0].meta().clone();
    modules.push(writer.builder.finish(meta));
    let outcome = check(&modules, 3);
    assert_eq!(check(&modules, 1), outcome, "the revisions differ");
    outcome
}

/// A theorem about two equal things on top of the examples for all rules, proved by
/// `Eq.refl`.
fn equation(ty: &str, left: &str, right: &str) -> Program {
    let (mut modules, library) = import(&fixture("rules-4.37.0"), usize::MAX).unwrap();
    let mut writer = Writer {
        builder: ModuleBuilder::new(Limits::default()),
        library: &library,
        digests: HashMap::new(),
    };
    let head = writer.head("equation", &format!("(Eq@1 {ty} {left} {right})"));
    let value = writer.term(&format!("(Eq.refl@1 {ty} {left})"));
    let all = Box::new([head.name]);
    writer.builder.add_decl(Decl::Theorem { head, value, all }).unwrap();
    let meta = modules[0].meta().clone();
    modules.push(writer.builder.finish(meta));
    program(&modules)
}

fn unfinished(program: &Program, options: &Options) -> String {
    match program.check(options) {
        Outcome::Unfinished { declaration: Some(name), reason } if name == "equation" => reason,
        other => panic!("{other:?}"),
    }
}

const TOO_LARGE: &str = "numbers are too large";
const TOO_MANY: &str = "too many terms";

#[test]
fn sizes_of_numbers_are_limited() {
    let usual = Options::new(3);
    let last_digit =
        |number: &str, digit: &str| equation("Nat", &format!("(Nat.mod {number} #2)"), digit);
    // The largest power of two that has 1 MiB, and the next one.
    let shifted = |bits: u64| last_digit(&format!("(Nat.shiftLeft #1 #{bits})"), "#0");
    assert_eq!(shifted((1 << 23) - 1).check(&usual), Outcome::Correct);
    for bits in [1 << 23, u64::from(u32::MAX), u64::MAX] {
        assert_eq!(unfinished(&shifted(bits), &usual), TOO_LARGE);
    }
    // Zero and one do not grow.
    for (term, digit) in [
        ("(Nat.shiftLeft #0 #4294967295)", "#0"),
        ("(Nat.pow #0 #4294967295)", "#0"),
        ("(Nat.pow #1 #4294967295)", "#1"),
    ] {
        assert_eq!(last_digit(term, digit).check(&usual), Outcome::Correct, "{term}");
    }
    assert_eq!(unfinished(&last_digit("(Nat.pow #2 #4294967295)", "#0"), &usual), TOO_LARGE);
}

#[test]
fn large_numbers_and_texts_count_as_terms() {
    let usual = Options { threads: 1, ..Options::new(3) };
    let few = Options { terms: 100_000, ..usual.clone() };
    let large = "(Nat.shiftLeft #1 #8388000)";
    // Each of these numbers needs as much memory as 16,384 terms.
    let digits = (1..=8).fold("#0".to_owned(), |sum, number| {
        format!("(Nat.add {sum} (Nat.mod (Nat.add {large} #{number}) #2))")
    });
    let digits = equation("Nat", &digits, "#4");
    assert_eq!(digits.check(&usual), Outcome::Correct);
    assert_eq!(unfinished(&digits, &few), TOO_MANY);

    // Every step of the recursion makes another large number.
    let recursion = format!("(Nat.rec@1 (fun Nat Nat) #0 (fun Nat Nat 0) {large})");
    assert_eq!(unfinished(&equation("Nat", &recursion, "#1"), &few), TOO_MANY);

    // A text becomes a list with some terms for each character.
    let text = "a".repeat(100_000);
    let text = equation("String", &format!("\"{text}"), "(String.ofList (List.nil@0 Char))");
    let expected = wrong("equation", "does not have its type");
    assert_eq!(text.check(&usual), expected);
    assert_eq!(unfinished(&text, &few), TOO_MANY);
}

/// A type can mention a constant with a very long name in each of many places. To look at
/// the parts of the name takes time, so they count as steps. Limits are only looked at
/// after thousands of steps, and here is nothing else that takes so many.
#[test]
fn parts_of_names_count_as_steps() {
    let library = Library::new();
    let mut writer = Writer {
        builder: ModuleBuilder::new(Limits::default()),
        library: &library,
        digests: HashMap::new(),
    };
    let long = vec!["n"; 10_000].join(".");
    let axiom = writer.head(&long, "Type");
    let name = axiom.name;
    writer.builder.add_decl(Decl::Axiom { head: axiom, is_unsafe: false }).unwrap();
    let levels = writer.builder.levels(&[]).unwrap();
    let own = writer.name("Long");
    let mut ty = writer.builder.expr(Expr::Const(own, levels)).unwrap();
    const FIELDS: u32 = 100;
    for _ in 0..FIELDS {
        let field = writer.builder.expr(Expr::Const(name, levels)).unwrap();
        let (name, info) = (NameId::ANONYMOUS, BinderInfo::Default);
        ty = writer.builder.expr(Expr::Pi { name, info, ty: field, body: ty }).unwrap();
    }
    let ctor = writer.name("Long.mk");
    let sort = writer.term("Type");
    let block = InductiveBlock {
        types: Box::new([InductiveType {
            head: Head { name: own, level_params: Box::new([]), ty: sort },
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            is_unsafe: false,
            all: Box::new([own]),
            ctors: Box::new([ctor]),
        }]),
        ctors: Box::new([Constructor {
            head: Head { name: ctor, level_params: Box::new([]), ty },
            inductive: own,
            index: 0,
            num_params: 0,
            num_fields: FIELDS,
            is_unsafe: false,
        }]),
        recursors: Box::new([]),
    };
    writer.builder.add_decl(Decl::Inductive(Box::new(block))).unwrap();
    let module = writer.builder.finish(Default::default());
    let options = Options { threads: 1, terms: 0, ..Options::new(3) };
    let expected =
        Outcome::Unfinished { declaration: Some("Long".to_owned()), reason: TOO_MANY.to_owned() };
    assert_eq!(program(&[module]).check(&options), expected);
}

/// One operation is not interrupted, but there is no answer after it.
#[test]
fn no_answer_comes_too_late() {
    let divisor = "(Nat.add (Nat.shiftLeft #1 #500000) #1)";
    let slow = format!("(Nat.mod (Nat.mod (Nat.shiftLeft #1 #1000000) {divisor}) #2)");
    let slow = equation("Nat", &slow, "#5");
    let usual = Options { threads: 1, ..Options::new(3) };
    assert_eq!(slow.check(&usual), wrong("equation", "does not have its type"));
    let timeout = Some(std::time::Duration::from_millis(3));
    match slow.check(&Options { timeout, ..usual }) {
        Outcome::Unfinished { reason, .. } => assert_eq!(reason, "out of time"),
        other => panic!("{other:?}"),
    }
}

/// Types that would make the theory inconsistent, or that Lean does not accept
/// for other reasons. None of them has its recursors, which are compared last.
#[test]
fn bad_inductive_types_are_rejected() {
    let plain = &[("T", "Type")][..];
    let with_param = &[("T", "(-> Type Type)")][..];
    let reserved = "uses the reserved prefix _nested";
    let position = "T.mk has a type of its block in a wrong position";
    let occurrence = "mentions one of its types with other parameters or levels";
    let missing = "has a wrong number of recursors";
    type Case<'a> = (&'a str, u32, &'a [(&'a str, &'a str)], &'a [(usize, &'a str, &'a str)]);
    let cases: &[Case<'_>] = &[
        // These are fine except for the recursors.
        (missing, 0, plain, &[]),
        (missing, 0, plain, &[(0, "T.mk", "(-> (-> Nat Nat) T T)")]),
        (missing, 1, with_param, &[(0, "T.mk", "(-> Type 0 (T 1))")]),
        (position, 0, plain, &[(0, "T.mk", "(-> (-> T Nat) T)")]),
        (position, 0, plain, &[(0, "T.mk", "(-> (-> (-> T Nat) Nat) T)")]),
        (position, 0, &[("T", "Prop")], &[(0, "T.mk", "(-> (-> T Rules.Falsum) T)")]),
        // The second parameter of `Rules.W` is where the types of a function's
        // arguments come from.
        (
            "a nested type has a type of its block in a wrong position",
            0,
            plain,
            &[(0, "T.mk", "(-> (Rules.W@0,0 Nat (fun Nat T)) T)")],
        ),
        (
            "T.mk has a field in a universe that is too large",
            0,
            plain,
            &[(0, "T.mk", "(-> Type T)")],
        ),
        ("T.mk does not construct its type", 0, plain, &[(0, "T.mk", "Nat")]),
        (
            "T.mk does not construct its type",
            0,
            &[("T", "(-> Type Type)")],
            &[(0, "T.mk", "(T (T Nat))")],
        ),
        (
            "T.mk does not construct its type",
            0,
            &[("T", "Type"), ("S", "Type")],
            &[(0, "T.mk", "S")],
        ),
        (occurrence, 1, with_param, &[(0, "T.mk", "(-> Type (T Nat) (T 1))")]),
        (occurrence, 1, with_param, &[(0, "T.mk", "(-> Type (T Nat))")]),
        ("has types in different universes", 0, &[("T", "Type"), ("S", "Type1")], &[]),
        (
            "has types with different parameters",
            1,
            &[("T", "(-> Type Type)"), ("S", "(-> Prop Type)")],
            &[],
        ),
        ("has a type or constructor with too few parameters", 1, plain, &[]),
        ("a type is expected", 0, &[("T", "Nat")], &[]),
        (
            "has a nested type whose parameters depend on local variables",
            0,
            plain,
            &[(0, "T.mk", "(-> T (Eq@1 T 0 0) T)")],
        ),
        (reserved, 0, &[("_nested.T", "Type")], &[(0, "_nested.T.mk", "_nested.T")]),
        // Also if the type is applied to its parameters, and without a constructor there is
        // nothing that Lean looks at.
        (
            reserved,
            1,
            &[("_nested.T", "(-> Type Type)")],
            &[(0, "_nested.T.mk", "(-> Type (_nested.T 0))")],
        ),
        (missing, 0, &[("_nested.T", "Type")], &[]),
        // In a constructor and in the type itself, of a constant and of a structure.
        (reserved, 0, plain, &[(0, "T.mk", "(-> _nested.a T)")]),
        (reserved, 0, plain, &[(0, "T.mk", "(-> (._nested.a Prop) T)")]),
        (reserved, 0, &[("T", "(-> _nested.a Type)")], &[]),
        (reserved, 0, &[("T", "(-> (._nested.a Prop) Type)")], &[]),
        (reserved, 0, &[("S", "Type"), ("T", "(-> _nested.a Type)")], &[]),
    ];
    for (reason, params, types, ctors) in cases {
        let given = Given { params: *params, types, ctors, recursors: &[] };
        let outcome = judge(&given);
        assert_eq!(outcome, wrong(types[0].0, reason), "{types:?} {ctors:?}");
    }
    // Constructors cannot use what follows from them.
    let given = Given {
        params: 0,
        types: plain,
        ctors: &[(0, "T.mk", "(-> T.rec T)")],
        recursors: &[("T.rec", "Type")],
    };
    assert_eq!(judge(&given), wrong("T", "unknown constant T.rec"));
}

/// `Level.succ` applied so often to a level.
fn successors(b: &mut ModuleBuilder, level: LevelId, count: usize) -> LevelId {
    (0..count).fold(level, |level, _| b.level(Level::Succ(level)).unwrap())
}

fn level_param(b: &mut ModuleBuilder, name: &str) -> (NameId, LevelId) {
    let text = b.string(name).unwrap();
    let name = b.name(Name::Str(NameId::ANONYMOUS, text)).unwrap();
    (name, b.level(Level::Param(name)).unwrap())
}

fn definition(b: &mut ModuleBuilder, name: &str, params: &[NameId], ty: ExprId, value: ExprId) {
    let text = b.string(name).unwrap();
    let name = b.name(Name::Str(NameId::ANONYMOUS, text)).unwrap();
    let head = Head { name, level_params: params.into(), ty };
    let (hints, safety) = (llvtp_ir::Hints::Abbrev, llvtp_ir::Safety::Safe);
    let all = Box::new([name]);
    b.add_decl(Decl::Definition { head, value, hints, safety, all }).unwrap();
}

/// They take as much memory as terms, and a small file can need any number of them.
#[test]
fn levels_count_as_terms() {
    const LARGE: usize = 2000;
    let usual = Options { threads: 1, ..Options::new(3) };
    let few = Options { terms: 100_000, ..usual.clone() };
    let params = |b: &mut ModuleBuilder| -> Vec<(NameId, LevelId)> {
        (0..100).map(|at| level_param(b, &format!("u{at}"))).collect()
    };

    // `c.{u} : Type (u + 2000)`, used with 100 different levels.
    let mut b = ModuleBuilder::new(Limits::default());
    let (u, level) = level_param(&mut b, "u");
    let large = successors(&mut b, level, LARGE);
    let larger = b.level(Level::Succ(large)).unwrap();
    let [ty, value] = [larger, large].map(|level| b.expr(Expr::Sort(level)).unwrap());
    definition(&mut b, "c", &[u], ty, value);
    let used = params(&mut b);
    let prop = b.expr(Expr::Sort(LevelId::ZERO)).unwrap();
    let info = BinderInfo::Default;
    let truth = b.expr(Expr::BVar(0)).unwrap();
    let mut value =
        b.expr(Expr::Pi { name: NameId::ANONYMOUS, info, ty: prop, body: truth }).unwrap();
    for &(_, level) in &used {
        let text = b.string("c").unwrap();
        let name = b.name(Name::Str(NameId::ANONYMOUS, text)).unwrap();
        let levels = b.levels(&[level]).unwrap();
        let ty = b.expr(Expr::Const(name, levels)).unwrap();
        value = b.expr(Expr::Pi { name: NameId::ANONYMOUS, info, ty, body: value }).unwrap();
    }
    let used: Vec<NameId> = used.into_iter().map(|(name, _)| name).collect();
    definition(&mut b, "equation", &used, prop, value);
    let instances = program(&[b.finish(llvtp_ir::Meta::default())]);

    // The maximum of 100 levels plus 2000, in two orders. To compare them, the
    // checker writes every part of the maximum with its 2000 successors.
    let mut b = ModuleBuilder::new(Limits::default());
    let used = params(&mut b);
    let [left, right] = [false, true].map(|reverse| {
        let mut levels: Vec<LevelId> = used.iter().map(|&(_, level)| level).collect();
        if reverse {
            levels.reverse();
        }
        let all = levels[1..]
            .iter()
            .fold(levels[0], |all, &level| b.level(Level::Max(level, all)).unwrap());
        successors(&mut b, all, LARGE)
    });
    let right = b.level(Level::Succ(right)).unwrap();
    let [ty, value] = [right, left].map(|level| b.expr(Expr::Sort(level)).unwrap());
    let used: Vec<NameId> = used.into_iter().map(|(name, _)| name).collect();
    definition(&mut b, "equation", &used, ty, value);
    let maximum = program(&[b.finish(llvtp_ir::Meta::default())]);

    for program in [instances, maximum] {
        assert_eq!(program.check(&usual), Outcome::Correct);
        assert_eq!(unfinished(&program, &few), TOO_MANY);
    }
}
