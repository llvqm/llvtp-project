use std::collections::HashMap;
use std::path::Path;

use llvtp_ir::{
    BinderInfo, Constructor, Decl, Digest, Expr, ExprId, Head, InductiveBlock, InductiveType,
    Level, LevelId, Library, Limits, Module, ModuleBuilder, Name, NameId, Recursor,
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
    let sources = ["witness-prop-eta", "witness-acc-intro"].map(fixture);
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
    assert!(noticed > 100, "{noticed}");
}

/// An inductive type to be written down in a few words. Terms are written like
/// `(-> (List@0 T) T)`: `->` makes function types and `fun` functions, numbers
/// are bound variables, counted from the inside, and constants have their levels
/// after an `@`.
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
        let kind = tokens.clone().next().filter(|token| matches!(*token, "->" | "fun"));
        if kind.is_some() {
            tokens.next();
        }
        let mut parts = Vec::new();
        while tokens.clone().next() != Some(")") {
            parts.push(self.next_term(tokens));
        }
        tokens.next();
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

/// Checks an inductive type on top of the examples for all rules.
fn judge(given: &Given<'_>) -> Outcome {
    let (mut modules, library) = import(&fixture("rules-4.37.0"), usize::MAX).unwrap();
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
    check(&modules, 3)
}

/// Types that would make the theory inconsistent, or that Lean does not accept
/// for other reasons. None of them has its recursors, which are compared last.
#[test]
fn bad_inductive_types_are_rejected() {
    let plain = &[("T", "Type")][..];
    let with_param = &[("T", "(-> Type Type)")][..];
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
        (
            "uses the reserved prefix _nested",
            0,
            &[("_nested.T", "Type")],
            &[(0, "_nested.T.mk", "_nested.T")],
        ),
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
