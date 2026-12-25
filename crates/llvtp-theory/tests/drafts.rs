//! What the drafts for Rocq and Agda refuse in modules that their importers do not make.

use llvtp_ir::{
    Constructor, Decl, Expr, ExprId, ExtNode, Head, InductiveBlock, InductiveType, Level, LevelId,
    Library, Limits, Meta, Module, ModuleBuilder, ModuleDigests, Name, NameId,
};
use llvtp_theory::agda::Node;
use llvtp_theory::rocq::{Constant, Fix, Match};
use llvtp_theory::{AuditOptions, Auditor, Manifest};

/// Why the audit refuses a module, one reason for each line.
fn reasons(manifest: &Manifest, module: &Module) -> String {
    let limits = Limits::default();
    let digests = ModuleDigests::compute(module, &limits).unwrap();
    let mut library = Library::new();
    let first = library.link(module, &digests, &limits).unwrap();
    let options = AuditOptions::default();
    let mut auditor = Auditor::new(manifest, &options);
    auditor.module(module, &digests, &library, first);
    match auditor.finish(&library) {
        Ok(_) => String::new(),
        Err(all) => all.iter().map(|reason| format!("{reason}\n")).collect(),
    }
}

struct Maker {
    builder: ModuleBuilder,
    meta: Meta,
}

impl Maker {
    fn new(manifest: &Manifest) -> Self {
        let release = &manifest.releases[0];
        let meta = Meta {
            theory: manifest.theory.clone(),
            theory_revision: release.revision,
            producer_name: release.producer.clone(),
            producer_version: release.version.clone(),
            producer_commit: release.commit.clone(),
            source_format: String::new(),
            source_version: String::new(),
        };
        Self { builder: ModuleBuilder::new(Limits::default()), meta }
    }

    fn name(&mut self, name: &str) -> NameId {
        name.split('.').fold(NameId::ANONYMOUS, |prefix, part| {
            let part = self.builder.string(part).unwrap();
            self.builder.name(Name::Str(prefix, part)).unwrap()
        })
    }

    fn constant(&mut self, name: &str) -> ExprId {
        let name = self.name(name);
        let none = self.builder.levels(&[]).unwrap();
        self.builder.expr(Expr::Const(name, none)).unwrap()
    }

    fn arrow(&mut self, ty: ExprId, body: ExprId) -> ExprId {
        let (name, info) = (NameId::ANONYMOUS, llvtp_ir::BinderInfo::Default);
        self.builder.expr(Expr::Pi { name, info, ty, body }).unwrap()
    }

    fn lam(&mut self, ty: ExprId, body: ExprId) -> ExprId {
        let (name, info) = (NameId::ANONYMOUS, llvtp_ir::BinderInfo::Default);
        self.builder.expr(Expr::Lam { name, info, ty, body }).unwrap()
    }

    fn ext(&mut self, node: ExtNode) -> ExprId {
        self.builder.ext(node).unwrap()
    }

    fn var(&mut self, index: u32) -> ExprId {
        self.builder.expr(Expr::BVar(index)).unwrap()
    }

    /// The lowest universe of types, as each theory has it.
    fn set(&mut self) -> ExprId {
        if self.meta.theory == "agda-draft" {
            let zero = self.ext(Node::Zero.node());
            self.ext(Node::Set(zero).node())
        } else {
            let one = self.builder.level(Level::Succ(LevelId::ZERO)).unwrap();
            self.builder.expr(Expr::Sort(one)).unwrap()
        }
    }

    /// `N : Set` with `N.zero : N` and `N.suc : N → N`.
    fn numbers(&mut self) -> InductiveBlock {
        let set = self.set();
        let ty = self.constant("T.N");
        let arrow = self.arrow(ty, ty);
        let names = ["T.N", "T.N.zero", "T.N.suc"].map(|name| self.name(name));
        let head = |name, ty| Head { name, level_params: Box::default(), ty };
        let ctor = |index: u32, ty| Constructor {
            head: head(names[index as usize + 1], ty),
            inductive: names[0],
            index,
            num_params: 0,
            num_fields: index,
            is_unsafe: false,
        };
        InductiveBlock {
            types: Box::new([InductiveType {
                head: head(names[0], set),
                num_params: 0,
                num_indices: 0,
                num_nested: 0,
                is_rec: true,
                is_reflexive: false,
                is_unsafe: false,
                all: Box::default(),
                ctors: Box::new([names[1], names[2]]),
            }]),
            ctors: Box::new([ctor(0, ty), ctor(1, arrow)]),
            recursors: Box::default(),
        }
    }

    fn declare(&mut self, decl: Decl) {
        self.builder.add_decl(decl).unwrap();
    }

    fn finish(self) -> Module {
        self.builder.finish(self.meta)
    }
}

/// Everything that is stored about a type has to be as it is for plain data. Neither
/// prover would see it if it was not, because source has no place for it.
#[test]
fn all_that_is_stored_about_data_has_to_be_right() {
    type Change = (&'static str, fn(&mut InductiveBlock));
    let changes: [Change; 14] = [
        ("params", |block| block.types[0].num_params = 1),
        ("indices", |block| block.types[0].num_indices = 1),
        ("nested", |block| block.types[0].num_nested = 1),
        ("not recursive", |block| block.types[0].is_rec = false),
        ("reflexive", |block| block.types[0].is_reflexive = true),
        ("unsafe", |block| block.types[0].is_unsafe = true),
        ("all", |block| block.types[0].all = Box::new([block.types[0].head.name])),
        ("type of a constructor", |block| block.ctors[0].head.ty = block.types[0].head.ty),
        ("its number", |block| block.ctors[1].index = 0),
        ("its params", |block| block.ctors[1].num_params = 1),
        ("its fields", |block| block.ctors[1].num_fields = 0),
        ("its type", |block| block.ctors[1].inductive = block.ctors[0].head.name),
        ("unsafe constructor", |block| block.ctors[1].is_unsafe = true),
        ("universe", |block| {
            block.types[0].head.level_params = Box::new([block.types[0].head.name]);
        }),
    ];
    for manifest in [Manifest::rocq_draft(), Manifest::agda_draft()] {
        let mut maker = Maker::new(&manifest);
        let good = maker.numbers();
        maker.declare(Decl::Inductive(Box::new(good)));
        assert_eq!(reasons(&manifest, &maker.finish()), "");
        let mut impossible = Vec::new();
        for (what, change) in &changes {
            let mut maker = Maker::new(&manifest);
            let mut block = maker.numbers();
            change(&mut block);
            if maker.builder.add_decl(Decl::Inductive(Box::new(block))).is_err() {
                impossible.push(*what);
                continue;
            }
            let reasons = reasons(&manifest, &maker.finish());
            assert!(reasons.contains("the inductive type `T.N` is not supported"), "{what}");
        }
        // The IR itself does not allow it.
        assert_eq!(impossible, ["its type"]);
    }
}

/// Constructors can take values of plain types that come before, and of no others.
#[test]
fn data_can_have_other_data_in_it() {
    for manifest in [Manifest::rocq_draft(), Manifest::agda_draft()] {
        for is_good in [true, false] {
            let mut maker = Maker::new(&manifest);
            let mut numbers = maker.numbers();
            numbers.types[0].is_reflexive = !is_good;
            maker.declare(Decl::Inductive(Box::new(numbers)));
            let mut other = maker.numbers();
            let [ty, one, two] = ["T.M", "T.M.zero", "T.M.suc"].map(|name| maker.name(name));
            let (numbers, own) = (maker.constant("T.N"), maker.constant("T.M"));
            other.types[0].head.name = ty;
            other.types[0].ctors = Box::new([one, two]);
            other.types[0].is_rec = false;
            for (ctor, name) in other.ctors.iter_mut().zip([one, two]) {
                (ctor.head.name, ctor.inductive) = (name, ty);
            }
            other.ctors[0].head.ty = own;
            other.ctors[1].head.ty = maker.arrow(numbers, own);
            maker.declare(Decl::Inductive(Box::new(other)));
            let reasons = reasons(&manifest, &maker.finish());
            assert_eq!(reasons.is_empty(), is_good, "{reasons}");
            assert_eq!(reasons.contains("`T.M` is not supported"), !is_good, "{reasons}");
        }
    }
}

/// A `fix` in a `fix` is found wherever it is, also behind constants.
#[test]
fn no_way_around_the_rule_for_fix() {
    let manifest = Manifest::rocq_draft();
    // The body of the outer function, from the type of numbers, a proper `fix` and the
    // name of a constant that is one.
    type Body = fn(&mut Maker, ExprId, ExprId, ExprId) -> ExprId;
    let bodies: [(&str, bool, Body); 8] = [
        ("nothing", true, |maker, _, _, _| maker.var(0)),
        ("itself", true, |maker, _, _, _| {
            let [function, argument] = [1, 0].map(|index| maker.var(index));
            maker.builder.expr(Expr::App(function, argument)).unwrap()
        }),
        ("an argument", false, |maker, _, fix, _| {
            let argument = maker.var(0);
            maker.builder.expr(Expr::App(fix, argument)).unwrap()
        }),
        ("a constant", false, |maker, _, _, constant| {
            let argument = maker.var(0);
            maker.builder.expr(Expr::App(constant, argument)).unwrap()
        }),
        ("a constant with the constant", false, |maker, _, _, _| {
            let (outer, argument) = (maker.constant("T.indirect"), maker.var(0));
            maker.builder.expr(Expr::App(outer, argument)).unwrap()
        }),
        ("a function", false, |maker, ty, _, constant| maker.lam(ty, constant)),
        ("the type of a function", false, |maker, _, _, constant| {
            let argument = maker.var(0);
            maker.lam(constant, argument)
        }),
        ("a branch", false, |maker, ty, _, constant| {
            let value = maker.var(0);
            let branch = |binders, expr| llvtp_ir::ExtChild { binders, expr };
            let (result, branches) = (branch(1, ty), vec![branch(0, value), branch(1, constant)]);
            maker.ext(Match { ty, result, value, branches }.node())
        }),
    ];
    for (what, is_good, body) in bodies {
        let mut maker = Maker::new(&manifest);
        let numbers = maker.numbers();
        maker.declare(Decl::Inductive(Box::new(numbers)));
        let ty = maker.constant("T.N");
        let arrow = maker.arrow(ty, ty);
        let define = |maker: &mut Maker, name: &str, value| {
            let head = Head { name: maker.name(name), level_params: Box::default(), ty: arrow };
            let constant = Constant { head, value, is_opaque: false, constraints: Vec::new() };
            let decl = constant.decl(&mut maker.builder).unwrap();
            maker.declare(decl);
        };
        let variable = maker.var(0);
        let identity = maker.lam(ty, variable);
        let fix = maker.ext(Fix { ty: arrow, body: identity, argument: 0 }.node());
        define(&mut maker, "T.direct", fix);
        let direct = maker.constant("T.direct");
        define(&mut maker, "T.indirect", direct);
        let inner = body(&mut maker, ty, fix, direct);
        let inner = maker.lam(ty, inner);
        let outer = maker.ext(Fix { ty: arrow, body: inner, argument: 0 }.node());
        define(&mut maker, "T.outer", outer);
        // It makes no difference how deep it is in a term.
        let around = maker.lam(ty, outer);
        define(&mut maker, "T.around", around);
        let expected: String = (["T.outer", "T.around"].iter())
            .map(|name| format!("`{name}` does not have the form that the theory requires\n"))
            .collect();
        let expected = if is_good { String::new() } else { expected };
        assert_eq!(reasons(&manifest, &maker.finish()), expected, "{what}");
    }
}
