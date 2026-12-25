use std::collections::{HashMap, HashSet};
use std::fmt::{self, Write};

use llvtp_ir::{
    Decl, Digest, Expr, ExprId, ExtDecl, Head, Level, LevelId, Module, ModuleDigests, Name, NameId,
};
use llvtp_theory::rocq::{Constant, Match, Relation};

/// Limit of all work, about one for each byte that is written or compared. Shared terms
/// are written each time, so that small modules can have a large source.
const MAX_WORK: usize = 16 << 20;

/// Nesting of terms, which is recursion here and in Rocq.
const MAX_DEPTH: usize = 1000;

/// Libraries whose declarations are Rocq's own.
const STANDARD: &str = "Corelib";

/// Something that cannot be written as Rocq source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitError(String);

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "cannot be written as Rocq source: {}", self.0)
    }
}

impl std::error::Error for EmitError {}

type Result<T> = std::result::Result<T, EmitError>;

fn cannot<T>(why: impl Into<String>) -> Result<T> {
    Err(EmitError(why.into()))
}

/// Modules as one file of Rocq source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    /// The logical name of the file, such as `["Transport"]`.
    pub library: Vec<String>,
    pub text: String,
    /// All declarations with their semantic closure digests, in order. Those of the
    /// standard library are not in the text, but Rocq must have the same.
    pub declarations: Vec<(String, Digest)>,
}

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

/// Writes modules as Rocq source that has the same declarations.
///
/// Rocq reads source through its elaborator, which fills in what is left out. As
/// little as possible is left out here, but the result still has to be compared with
/// the modules.
#[derive(Debug, Default)]
pub struct Emitter {
    known: HashMap<String, Known>,
    library: Option<String>,
    required: Vec<String>,
    body: String,
    work: usize,
    declarations: Vec<(String, Digest)>,
}

impl Emitter {
    pub fn new() -> Self {
        Self::default()
    }

    /// Approximate memory in use, in bytes.
    pub fn memory(&self) -> u64 {
        (self.body.capacity() + 200 * (self.known.len() + self.declarations.len())) as u64
    }

    pub fn module(&mut self, module: &Module, digests: &ModuleDigests) -> Result<()> {
        for id in module.decl_ids() {
            let decl = module.decl(id);
            let name = path(module, decl.name())?;
            let in_decl = |error: EmitError| EmitError(format!("`{name}`: {}", error.0));
            self.decl(module, decl, &name).map_err(in_decl)?;
            self.declarations.push((name, digests.decl(id).semantic_closure));
        }
        Ok(())
    }

    pub fn finish(self) -> Result<Source> {
        let Some(library) = self.library else {
            return cannot("everything is in the standard library");
        };
        let mut text = String::from("(* Written by LLVTP. *)\n");
        for required in &self.required {
            text.push_str(&format!("Require {required}.\n"));
        }
        text.push_str(&self.body);
        let library = library.split('.').map(str::to_owned).collect();
        Ok(Source { library, text, declarations: self.declarations })
    }

    fn decl(&mut self, module: &Module, decl: &Decl, name: &str) -> Result<()> {
        let Some((library, short)) = name.rsplit_once('.') else {
            return cannot("it is not in a library");
        };
        let is_standard = library.split('.').next() == Some(STANDARD);
        if is_standard {
            if !self.required.iter().any(|known| known == library) {
                self.required.push(library.to_owned());
            }
        } else if *self.library.get_or_insert_with(|| library.to_owned()) != library {
            return cannot("it is not in the same library as those before");
        }
        match decl {
            Decl::Inductive(block) => {
                let [ty] = &*block.types else { return cannot("mutual inductive types") };
                if !is_standard {
                    return cannot("inductive types are not supported yet");
                }
                let ctors = (block.ctors.iter())
                    .map(|ctor| Ok((path(module, ctor.head.name)?, ctor.num_fields)))
                    .collect::<Result<Vec<_>>>()?;
                let (params, indices) = (ty.num_params, ty.num_indices);
                self.know(module, &ty.head, Some(Shape { params, indices, ctors }))?;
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
        let universes = names.map(|&name| path(module, name)).collect::<Result<_>>()?;
        self.known.insert(path(module, head.name)?, Known { universes, shape });
        Ok(())
    }

    fn constant(&mut self, module: &Module, ext: &ExtDecl, name: &str, short: &str) -> Result<()> {
        let Some(constant) = Constant::read(module, ext) else {
            return cannot("it does not have the form of the theory");
        };
        // Rocq names the universes of a constant after it.
        let own = (constant.head.level_params.iter())
            .map(|&universe| {
                let universe = path(module, universe)?;
                match universe.strip_prefix(name).and_then(|rest| rest.strip_prefix('.')) {
                    Some(own) if !own.contains('.') => Ok(own.to_owned()),
                    _ => cannot(format!("`{universe}` is not a universe of it")),
                }
            })
            .collect::<Result<Vec<_>>>()?;
        let mut writer = Writer {
            module,
            known: &self.known,
            constant: name,
            scope: Vec::new(),
            taken: HashSet::new(),
            depth: 0,
            work: &mut self.work,
            out: &mut self.body,
        };
        let keyword = if constant.is_opaque { "Theorem" } else { "Definition" };
        writer.put(&format!("\n{keyword} {short}@{{{} |", own.join(" ")))?;
        for (at, constraint) in constant.constraints.iter().enumerate() {
            let relation = match constraint.relation {
                Relation::Less => "<",
                Relation::LessOrEqual => "<=",
            };
            let (left, right) = (writer.level(constraint.left)?, writer.level(constraint.right)?);
            let comma = if at == 0 { "" } else { "," };
            writer.put(&format!("{comma} {left} {relation} {right}"))?;
        }
        writer.put("} :\n  ")?;
        writer.term(constant.head.ty)?;
        // The form of `Proof` with a term needs no tactics.
        writer.put(if constant.is_opaque { ".\nProof\n  " } else { " :=\n  " })?;
        writer.term(constant.value)?;
        writer.put(".\n")
    }
}

struct Writer<'a> {
    module: &'a Module,
    known: &'a HashMap<String, Known>,
    constant: &'a str,
    /// Names of the bound variables, innermost last. `None` cannot be referred to.
    scope: Vec<Option<String>>,
    /// The same names, which all differ.
    taken: HashSet<String>,
    depth: usize,
    work: &'a mut usize,
    out: &'a mut String,
}

impl Writer<'_> {
    fn spend(&mut self, work: usize) -> Result<()> {
        *self.work = self.work.saturating_add(work);
        if *self.work > MAX_WORK { cannot("it is too large") } else { Ok(()) }
    }

    fn put(&mut self, text: &str) -> Result<()> {
        self.spend(text.len())?;
        self.out.push_str(text);
        Ok(())
    }

    fn path(&mut self, name: NameId) -> Result<String> {
        let path = path(self.module, name)?;
        self.spend(path.len())?;
        Ok(path)
    }

    /// Writes a term so that it needs no parentheses around it.
    fn term(&mut self, id: ExprId) -> Result<()> {
        if self.depth == MAX_DEPTH {
            return cannot("terms are nested too deeply");
        }
        self.depth += 1;
        let known = self.known;
        match self.module.expr(id) {
            Expr::BVar(index) => {
                let at = self.scope.len().checked_sub(index as usize + 1);
                match at.and_then(|at| self.scope[at].clone()) {
                    Some(name) => self.put(&name)?,
                    None => return cannot("a variable without a name is used"),
                }
            }
            Expr::Sort(level) => {
                let sort = self.sort(level)?;
                self.put(&sort)?;
            }
            Expr::Const(name, levels) => {
                let name = self.path(name)?;
                let Some(constant) = known.get(&name) else {
                    return cannot(format!("`{name}` is not known"));
                };
                let levels = self.module.level_list(levels);
                let mut fits = levels.len() == constant.universes.len();
                for (&level, own) in levels.iter().zip(&constant.universes) {
                    fits = fits && self.level(level)? == self.universe(own);
                }
                if !fits {
                    return cannot(format!("`{name}` is used with other universes than its own"));
                }
                self.put(&format!("@{name}"))?;
            }
            Expr::App(..) => {
                let (head, arguments) = self.spine(id);
                self.put("(")?;
                self.term(head)?;
                for argument in arguments {
                    self.put(" ")?;
                    self.term(argument)?;
                }
                self.put(")")?;
            }
            expr @ (Expr::Lam { name, ty, body, .. } | Expr::Pi { name, ty, body, .. }) => {
                let is_lam = matches!(expr, Expr::Lam { .. });
                let name = match self.module.names()[name.index()] {
                    Name::Anonymous => None,
                    Name::Str(NameId::ANONYMOUS, name) => {
                        let name = self.module.string(name);
                        check_identifier(name)?;
                        Some(self.fresh(name)?)
                    }
                    _ => return cannot("the name of a variable has several parts"),
                };
                let shown = name.as_deref().unwrap_or("_");
                self.put(&format!("({} {shown} : ", if is_lam { "fun" } else { "forall" }))?;
                self.term(ty)?;
                self.put(if is_lam { " => " } else { ", " })?;
                self.under(vec![name], body)?;
                self.put(")")?;
            }
            Expr::Ext(ext) => {
                let Some(node) = Match::read(self.module.ext(ext)) else {
                    return cannot("an extension does not have the form of the theory");
                };
                self.matching(&node)?;
            }
            Expr::Let { .. } | Expr::NatLit(_) | Expr::StrLit(_) | Expr::Proj { .. } => {
                return cannot("the theory has no such terms");
            }
        }
        self.depth -= 1;
        Ok(())
    }

    fn matching(&mut self, node: &Match) -> Result<()> {
        let (head, params) = self.spine(node.ty);
        let Expr::Const(name, _) = self.module.expr(head) else {
            return cannot("a match is not on an inductive type");
        };
        let (known, name) = (self.known, self.path(name)?);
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
        let len = self.out.len();
        self.term(node.ty)?;
        self.out.truncate(len);

        self.put("(match ")?;
        self.term(node.value)?;
        let mut bound = self.bind("i", shape.indices)?;
        bound.extend(self.bind("e", 1)?);
        let [indices @ .., own] = &bound[..] else { unreachable!("it has at least one") };
        self.put(&format!(" as {own} in @{name}{blanks}"))?;
        for index in indices {
            self.put(&format!(" {index}"))?;
        }
        self.put(" return ")?;
        self.under(bound.into_iter().map(Some).collect(), node.result.expr)?;
        self.put(" with")?;
        for (branch, (ctor, fields)) in node.branches.iter().zip(&shape.ctors) {
            let bound = self.bind("a", *fields)?;
            self.put(&format!(" | @{ctor}{blanks}"))?;
            for field in &bound {
                self.put(&format!(" {field}"))?;
            }
            self.put(" => ")?;
            self.under(bound.into_iter().map(Some).collect(), branch.expr)?;
        }
        self.put(" end)")
    }

    /// Writes a term under some more variables.
    fn under(&mut self, names: Vec<Option<String>>, body: ExprId) -> Result<()> {
        let len = self.scope.len();
        self.taken.extend(names.iter().flatten().cloned());
        self.scope.extend(names);
        self.term(body)?;
        for name in self.scope.drain(len..).flatten() {
            self.taken.remove(&name);
        }
        Ok(())
    }

    fn spine(&self, mut id: ExprId) -> (ExprId, Vec<ExprId>) {
        let mut arguments = Vec::new();
        while let Expr::App(function, argument) = self.module.expr(id) {
            arguments.push(argument);
            id = function;
        }
        arguments.reverse();
        (id, arguments)
    }

    /// The name itself, unless it would hide another variable.
    fn fresh(&mut self, name: &str) -> Result<String> {
        let mut candidate = name.to_owned();
        let mut number = 0u32;
        while self.taken.contains(&candidate) {
            self.spend(candidate.len())?;
            candidate = format!("{name}{number}");
            number += 1;
        }
        Ok(candidate)
    }

    /// Different new names for variables that have none.
    fn bind(&mut self, name: &str, count: u32) -> Result<Vec<String>> {
        let mut names = Vec::new();
        for number in 0..count {
            // The count is only a number in a file.
            self.spend(1)?;
            names.push(self.fresh(&format!("{name}_{number}_"))?);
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
        match self.module.levels()[id.index()] {
            Level::Zero => Ok("Set".into()),
            Level::Param(name) => {
                let path = self.path(name)?;
                Ok(self.universe(&path))
            }
            _ => cannot("a universe that is not a variable"),
        }
    }

    fn sort(&mut self, id: LevelId) -> Result<String> {
        match self.module.levels()[id.index()] {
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
            self.spend(1)?;
            match self.module.levels()[id.index()] {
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

/// A name whose components are identifiers, joined by dots.
///
/// Names come from a file, and Rocq's source can also write files. So nothing gets
/// into the source that is not certainly a name.
fn path(module: &Module, name: NameId) -> Result<String> {
    let mut parts = Vec::new();
    let mut rest = name;
    loop {
        rest = match module.names()[rest.index()] {
            Name::Anonymous => break,
            Name::Str(prefix, part) => {
                let part = module.string(part);
                check_identifier(part)?;
                parts.push(part);
                prefix
            }
            Name::Num(..) => return cannot("a name with a number"),
        };
        if parts.len() > MAX_DEPTH {
            return cannot("a name has too many parts");
        }
    }
    parts.reverse();
    Ok(parts.join("."))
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

fn check_identifier(text: &str) -> Result<()> {
    let mut bytes = text.bytes();
    let starts = bytes.next().is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_');
    let continues = bytes.all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'\''));
    if starts && continues && !KEYWORDS.contains(&text) {
        return Ok(());
    }
    cannot(format!("{:?} is not a plain identifier", text.chars().take(80).collect::<String>()))
}
