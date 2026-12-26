use std::collections::HashMap;
use std::fmt::Write;

use llvtp_ir::{
    BinderInfo, Decl, Expr, ExprId, ExtDecl, Head, InductiveBlock, Level, LevelId, LevelsId,
    Module, ModuleDigests, NameId,
};
use llvtp_source::{Draft, EmitError, EmitSource, Language, Source, Text, cannot};
use llvtp_theory::rocq::{Constant, Fix, Match, Relation};

/// Libraries whose declarations are Rocq's own.
const STANDARD: &str = "Corelib";

type Result<T> = std::result::Result<T, EmitError>;

/// What uses of a constant have to agree with.
#[derive(Debug)]
struct Known {
    universes: Vec<String>,
    /// For inductive types.
    shape: Option<Shape>,
}

#[derive(Debug, Clone)]
struct Shape {
    params: u32,
    indices: u32,
    /// Constructors and the number of their arguments without parameters.
    ctors: Vec<(String, u32)>,
}

/// Writes modules as Rocq source.
#[derive(Debug, Default)]
pub struct Emitter {
    known: HashMap<String, Known>,
    required: Vec<String>,
    draft: Draft,
}

impl Emitter {
    pub fn new() -> Self {
        Self::default()
    }
}

impl EmitSource for Emitter {
    fn module(&mut self, module: &Module, digests: &ModuleDigests) -> Result<()> {
        for id in module.decl_ids() {
            let decl = module.decl(id);
            let name = ROCQ.path(module, decl.name())?;
            let in_decl = |error: EmitError| error.in_declaration(&name);
            self.decl(module, decl, &name).map_err(in_decl)?;
            self.draft.declared(name, digests.decl(id).semantic_closure);
        }
        Ok(())
    }

    fn memory(&self) -> u64 {
        self.draft.memory() + 200 * self.known.len() as u64
    }

    fn finish(self: Box<Self>) -> Result<Source> {
        let required = self.required;
        self.draft.finish(|_| {
            let mut head = String::from("(* Written by LLVTP. *)\n");
            for library in &required {
                head.push_str(&format!("Require {library}.\n"));
            }
            head
        })
    }
}

impl Emitter {
    fn decl(&mut self, module: &Module, decl: &Decl, name: &str) -> Result<()> {
        let Some((library, short)) = name.rsplit_once('.') else {
            return cannot("it is not in a library");
        };
        let is_standard = library.split('.').next() == Some(STANDARD);
        if is_standard {
            if !self.required.iter().any(|known| known == library) {
                self.required.push(library.to_owned());
            }
        } else {
            self.draft.belongs(library)?;
        }
        match decl {
            Decl::Inductive(block) => {
                let [ty] = &*block.types else { return cannot("mutual inductive types") };
                let ctors = (block.ctors.iter())
                    .map(|ctor| Ok((ROCQ.path(module, ctor.head.name)?, ctor.num_fields)))
                    .collect::<Result<Vec<_>>>()?;
                let (params, indices) = (ty.num_params, ty.num_indices);
                self.know(module, &ty.head, Some(Shape { params, indices, ctors }))?;
                if !is_standard {
                    self.data(module, block, name)?;
                }
                block.ctors.iter().try_for_each(|ctor| self.know(module, &ctor.head, None))
            }
            Decl::Ext(ext) => {
                if !is_standard {
                    self.constant(module, ext, name, short)?;
                }
                self.know(module, &ext.head, None)
            }
            _ => cannot(format!("{} declarations", decl.kind())),
        }
    }

    fn know(&mut self, module: &Module, head: &Head, shape: Option<Shape>) -> Result<()> {
        let names = head.level_params.iter();
        let universes = names.map(|&name| ROCQ.path(module, name)).collect::<Result<_>>()?;
        self.known.insert(ROCQ.path(module, head.name)?, Known { universes, shape });
        Ok(())
    }

    fn data(&mut self, module: &Module, block: &InductiveBlock, name: &str) -> Result<()> {
        let ty = &block.types[0];
        if ty.num_indices != 0 || !ty.head.level_params.is_empty() {
            return cannot("inductive types with indices or universes");
        }
        // While it is being declared, it has only its short name. No variable may have it.
        let (library, short) = name.rsplit_once('.').unwrap_or_default();
        self.draft.reserve(short);
        let text = self.draft.text(module, &ROCQ);
        let mut writer = Writer { known: &self.known, constant: name, is_declared: false, text };
        // Rocq would declare more than this.
        writer.text.put(&format!("\nUnset Elimination Schemes.\nInductive {short}"))?;
        let mut result = ty.head.ty;
        let mut domains = Vec::new();
        for _ in 0..ty.num_params {
            let (param, domain, rest) = writer.text.parameter(result)?;
            writer.text.put(&format!(" ({param} : "))?;
            writer.term(domain)?;
            writer.text.put(")")?;
            writer.text.bind([Some(param)]);
            domains.push(domain);
            result = rest;
        }
        writer.text.put(" : ")?;
        writer.term(result)?;
        writer.text.put(" :=")?;
        for ctor in &block.ctors {
            let full = ROCQ.path(module, ctor.head.name)?;
            let own = full.strip_prefix(library).and_then(|own| own.strip_prefix('.'));
            let Some(own) = own.filter(|own| !own.contains('.')) else {
                return cannot(format!("the constructor `{full}` is in another library"));
            };
            writer.text.put(&format!("\n  | {own} : "))?;
            let body = writer.text.constructor_body(ctor, &domains, BinderInfo::Default)?;
            writer.term(body)?;
        }
        writer.text.put(".\n")
    }

    fn constant(&mut self, module: &Module, ext: &ExtDecl, name: &str, short: &str) -> Result<()> {
        let Some(constant) = Constant::read(module, ext) else {
            return cannot("it does not have the form of the theory");
        };
        // Rocq names the universes of a constant after it.
        let own = (constant.head.level_params.iter())
            .map(|&universe| {
                let universe = ROCQ.path(module, universe)?;
                match universe.strip_prefix(name).and_then(|rest| rest.strip_prefix('.')) {
                    Some(own) if !own.contains('.') => Ok(own.to_owned()),
                    _ => cannot(format!("`{universe}` is not a universe of it")),
                }
            })
            .collect::<Result<Vec<_>>>()?;
        let text = self.draft.text(module, &ROCQ);
        let mut writer = Writer { known: &self.known, constant: name, is_declared: true, text };
        let keyword = if constant.is_opaque { "Theorem" } else { "Definition" };
        writer.text.put(&format!("\n{keyword} {short}@{{{} |", own.join(" ")))?;
        for (at, constraint) in constant.constraints.iter().enumerate() {
            let relation = match constraint.relation {
                Relation::Less => "<",
                Relation::LessOrEqual => "<=",
            };
            let (left, right) = (writer.level(constraint.left)?, writer.level(constraint.right)?);
            let comma = if at == 0 { "" } else { "," };
            writer.text.put(&format!("{comma} {left} {relation} {right}"))?;
        }
        writer.text.put("} :\n  ")?;
        writer.term(constant.head.ty)?;
        // The form of `Proof` with a term needs no tactics.
        writer.text.put(if constant.is_opaque { ".\nProof\n  " } else { " :=\n  " })?;
        writer.term(constant.value)?;
        writer.text.put(".\n")
    }
}

struct Writer<'a> {
    known: &'a HashMap<String, Known>,
    constant: &'a str,
    /// Whether what is being written can refer to itself by its full name.
    is_declared: bool,
    text: Text<'a>,
}

impl Writer<'_> {
    /// Writes a term so that it needs no parentheses around it.
    fn term(&mut self, id: ExprId) -> Result<()> {
        self.text.enter()?;
        let module = self.text.module;
        match module.expr(id) {
            Expr::BVar(index) => {
                let name = self.text.variable(index)?;
                self.text.put(&name)?;
            }
            Expr::Sort(level) => {
                let sort = self.sort(level)?;
                self.text.put(&sort)?;
            }
            Expr::Const(name, levels) => {
                self.text.put("(")?;
                self.reference(name, levels)?;
                self.text.put(")")?;
            }
            Expr::App(..) => {
                let (head, arguments) = self.text.spine(id);
                self.text.put("(")?;
                match module.expr(head) {
                    Expr::Const(name, levels) => self.reference(name, levels)?,
                    _ => self.term(head)?,
                }
                for argument in arguments {
                    self.text.put(" ")?;
                    self.term(argument)?;
                }
                self.text.put(")")?;
            }
            expr @ (Expr::Lam { name, ty, body, .. } | Expr::Pi { name, ty, body, .. }) => {
                let is_lam = matches!(expr, Expr::Lam { .. });
                let name = self.bound(name)?;
                let shown = name.as_deref().unwrap_or("_");
                self.text.put(&format!("({} {shown} : ", if is_lam { "fun" } else { "forall" }))?;
                self.term(ty)?;
                self.text.put(if is_lam { " => " } else { ", " })?;
                self.under(vec![name], body)?;
                self.text.put(")")?;
            }
            Expr::Ext(ext) => {
                let node = self.text.module.ext(ext);
                if let Some(node) = Match::read(node) {
                    self.matching(&node)?;
                } else if let Some(node) = Fix::read(node) {
                    self.fix(&node)?;
                } else {
                    return cannot("an extension does not have the form of the theory");
                }
            }
            Expr::Let { .. } | Expr::NatLit(_) | Expr::StrLit(_) | Expr::Proj { .. } => {
                return cannot("the theory has no such terms");
            }
        }
        self.text.leave();
        Ok(())
    }

    /// Writes a constant so that it takes all its arguments. As an argument itself it
    /// needs parentheses.
    fn reference(&mut self, name: NameId, levels: LevelsId) -> Result<()> {
        let name = self.text.path(name)?;
        let Some(constant) = self.known.get(&name) else {
            return cannot(format!("`{name}` is not known"));
        };
        let levels = self.text.module.level_list(levels);
        let mut fits = levels.len() == constant.universes.len();
        for (&level, own) in levels.iter().zip(&constant.universes) {
            fits = fits && self.level(level)? == self.universe(own);
        }
        if !fits {
            return cannot(format!("`{name}` is used with other universes than its own"));
        }
        match name.rsplit_once('.') {
            Some((_, short)) if !self.is_declared && name == self.constant => {
                self.text.put(short)?;
            }
            _ => self.text.put(&format!("@{name}"))?,
        }
        Ok(())
    }

    /// The name that a variable gets here.
    fn bound(&mut self, name: NameId) -> Result<Option<String>> {
        let Some(name) = self.text.stored_name(name)?.map(str::to_owned) else { return Ok(None) };
        ROCQ.check(&name)?;
        self.text.fresh(&name).map(Some)
    }

    fn matching(&mut self, node: &Match) -> Result<()> {
        let (head, params) = self.text.spine(node.ty);
        let Expr::Const(name, _) = self.text.module.expr(head) else {
            return cannot("a match is not on an inductive type");
        };
        let (known, name) = (self.known, self.text.path(name)?);
        let Some(shape) = known.get(&name).and_then(|known| known.shape.as_ref()) else {
            return cannot(format!("`{name}` is not an inductive type"));
        };
        // Everything that Rocq computes from the type has to fit, because it is
        // the reason why it can be left out.
        let fits = params.len() == shape.params as usize
            && shape.indices.checked_add(1) == Some(node.result.binders)
            && node.branches.len() == shape.ctors.len()
            && (node.branches.iter().zip(&shape.ctors))
                .all(|(branch, ctor)| branch.binders == ctor.1);
        if !fits {
            return cannot(format!("a match does not fit the type `{name}`"));
        }
        let blanks = " _".repeat(params.len());
        // Its universes are those of the type, which is checked by writing it. The
        // text itself is not needed: Rocq finds the parameters by the value.
        let len = self.text.len();
        self.term(node.ty)?;
        self.text.truncate(len);

        self.text.put("(match ")?;
        self.term(node.value)?;
        let mut bound = self.bind("i", shape.indices)?;
        bound.extend(self.bind("e", 1)?);
        let [indices @ .., own] = &bound[..] else { unreachable!("it has at least one") };
        self.text.put(&format!(" as {own} in @{name}{blanks}"))?;
        for index in indices {
            self.text.put(&format!(" {index}"))?;
        }
        self.text.put(" return ")?;
        self.under(bound.into_iter().map(Some).collect(), node.result.expr)?;
        self.text.put(" with")?;
        for (branch, (ctor, fields)) in node.branches.iter().zip(&shape.ctors) {
            let bound = self.bind("a", *fields)?;
            self.text.put(&format!(" | @{ctor}{blanks}"))?;
            for field in &bound {
                self.text.put(&format!(" {field}"))?;
            }
            self.text.put(" => ")?;
            self.under(bound.into_iter().map(Some).collect(), branch.expr)?;
        }
        self.text.put(" end)")
    }

    /// Writes `(fix f (x : A) {struct x} : B := body)` with all arguments up to the one
    /// that gets smaller. The others stay in the type and the body.
    fn fix(&mut self, node: &Fix) -> Result<()> {
        let module = self.text.module;
        let itself = self.bind("f", 1)?;
        self.text.put(&format!("(fix {}", itself[0]))?;
        let mut names = Vec::new();
        let (mut ty, mut body, mut outer) = (node.ty, node.body, None);
        for at in 0..=node.argument {
            let (Expr::Pi { name, ty: domain, body: result, .. }, Expr::Lam { body: rest, .. }) =
                (module.expr(ty), module.expr(body))
            else {
                return cannot("a fixpoint has fewer arguments than it says");
            };
            // It cannot be called in its own type.
            let shown = match self.bound(name)? {
                Some(name) if name != itself[0] => name,
                _ => self.bind("a", 1)?.remove(0),
            };
            self.text.put(&format!(" ({shown} : "))?;
            self.term(domain)?;
            self.text.put(")")?;
            let len = self.text.bind([Some(shown.clone())]);
            outer.get_or_insert(len);
            if at == node.argument {
                self.text.put(&format!(" {{struct {shown}}}"))?;
            }
            names.push(Some(shown));
            (ty, body) = (result, rest);
        }
        self.text.put(" : ")?;
        self.term(ty)?;
        self.text.unbind(outer.expect("there is at least one argument"));
        self.text.put(" := ")?;
        names.insert(0, Some(itself[0].clone()));
        self.under(names, body)?;
        self.text.put(")")
    }

    /// Writes a term under some more variables.
    fn under(&mut self, names: Vec<Option<String>>, body: ExprId) -> Result<()> {
        let len = self.text.bind(names);
        self.term(body)?;
        self.text.unbind(len);
        Ok(())
    }

    /// Different new names for variables that have none.
    fn bind(&mut self, name: &str, count: u32) -> Result<Vec<String>> {
        let mut names = Vec::new();
        for number in 0..count {
            // The count is only a number in a file.
            self.text.spend(1)?;
            names.push(self.text.fresh(&format!("{name}_{number}_"))?);
        }
        Ok(names)
    }

    /// A universe by its name within the declaration.
    fn universe(&self, path: &str) -> String {
        match path.strip_prefix(self.constant).and_then(|rest| rest.strip_prefix('.')) {
            Some(own) => own.to_owned(),
            None => path.to_owned(),
        }
    }

    /// A single universe, as in a list of universes or a constraint.
    fn level(&mut self, id: LevelId) -> Result<String> {
        match self.text.module.levels()[id.index()] {
            Level::Zero => Ok("Set".into()),
            Level::Param(name) => {
                let path = self.text.path(name)?;
                Ok(self.universe(&path))
            }
            _ => cannot("a universe that is not a variable"),
        }
    }

    fn sort(&mut self, id: LevelId) -> Result<String> {
        match self.text.module.levels()[id.index()] {
            Level::Zero => Ok("Prop".into()),
            Level::Succ(LevelId::ZERO) => Ok("Set".into()),
            Level::Succ(level) => {
                let parts = self.parts(level)?;
                Ok(match &parts[..] {
                    [part] => format!("Type@{{{part}}}"),
                    parts => format!("Type@{{max({})}}", parts.join(", ")),
                })
            }
            _ => cannot("a sort that may be `Prop` or not"),
        }
    }

    /// The universes, with what is added to each, whose maximum a level is.
    fn parts(&mut self, id: LevelId) -> Result<Vec<String>> {
        let (mut parts, mut open) = (Vec::new(), vec![(id, 0usize)]);
        while let Some((id, added)) = open.pop() {
            self.text.spend(1)?;
            match self.text.module.levels()[id.index()] {
                Level::Succ(level) => open.push((level, added + 1)),
                Level::Max(left, right) => open.extend([(right, added), (left, added)]),
                Level::Zero | Level::Param(_) => {
                    let mut part = self.level(id)?;
                    if added > 0 {
                        let _ = write!(part, "+{added}");
                    }
                    parts.push(part);
                }
                Level::IMax(..) => return cannot("the theory has no such universes"),
            }
        }
        Ok(parts)
    }
}

/// What Rocq reads as something else than a name.
const KEYWORDS: [&str; 30] = [
    "_",
    "Axiom",
    "CoFixpoint",
    "Definition",
    "Fixpoint",
    "Hypothesis",
    "Parameter",
    "Prop",
    "SProp",
    "Set",
    "Theorem",
    "Type",
    "Variable",
    "as",
    "at",
    "cofix",
    "else",
    "end",
    "fix",
    "for",
    "forall",
    "fun",
    "if",
    "in",
    "let",
    "match",
    "return",
    "then",
    "where",
    "with",
];

static ROCQ: Language = Language {
    is_plain: |text| {
        let mut bytes = text.bytes();
        let starts = bytes.next().is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_');
        starts && bytes.all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'\''))
    },
    keywords: &KEYWORDS,
};
