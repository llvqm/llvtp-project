use std::collections::HashMap;
use std::io::BufRead;
use std::rc::Rc;

use llvtp_ir::{
    BinderInfo, Constructor, Decl, Expr, ExprId, Head, InductiveBlock, InductiveType, IrError,
    Limits, Meta, Module, ModuleBuilder, Name, NameId,
};
use llvtp_source::{ImportError, Lines};
use llvtp_theory::Manifest;
use llvtp_theory::agda::{Function, Node};
use serde::Deserialize;

use crate::names::{AGDA, is_equality};

/// The only format that exists.
const FORMAT: (&str, &str) = ("agda-export", "0.1");

/// One line. It has exactly one of these.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct Line {
    meta: Option<MetaLine>,
    data: Option<DataLine>,
    function: Option<FunctionLine>,
    end: Option<EndLine>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MetaLine {
    format: Format,
    /// The version of Agda.
    agda: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Format {
    name: String,
    version: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct DataLine {
    name: String,
    /// Terms are words in the order in which a stack needs them.
    #[serde(rename = "type")]
    ty: String,
    params: u32,
    constructors: Vec<ConstructorLine>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ConstructorLine {
    name: String,
    #[serde(rename = "type")]
    ty: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FunctionLine {
    name: String,
    #[serde(rename = "type")]
    ty: String,
    clauses: Vec<ClauseLine>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClauseLine {
    variables: Vec<VariableLine>,
    patterns: String,
    /// For each pattern, `v` or `h` if it is hidden.
    kinds: String,
    result: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct VariableLine {
    name: String,
    hidden: bool,
    #[serde(rename = "type")]
    ty: String,
}

/// The last line, by which a file that was cut off is noticed.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct EndLine {
    declarations: usize,
}

type Result<T> = std::result::Result<T, String>;

fn text(error: IrError) -> String {
    error.to_string()
}

/// Reads an export as one module.
pub fn import(
    manifest: &Manifest,
    limits: &Limits,
    input: impl BufRead,
) -> std::result::Result<Module, ImportError> {
    let mut reader = Reader {
        manifest,
        builder: ModuleBuilder::new(limits.clone()),
        meta: None,
        known: HashMap::new(),
        declarations: 0,
        ended: false,
    };
    llvtp_source::read(&mut reader, limits, input)?;
    let meta = reader.meta.expect("checked at the end");
    Ok(reader.builder.finish(meta))
}

/// What is known about a constant that was declared.
#[derive(Debug, Clone)]
struct Known {
    name: NameId,
    /// Which arguments are hidden, as far as the type shows it.
    hidden: Rc<[bool]>,
    /// The parameters, if it is a constructor. Patterns do not have them.
    params: usize,
}

impl Known {
    /// The IR does not say at an application whether the argument is hidden. So this has
    /// to follow from the type.
    fn agrees(&self, argument: usize, is_hidden: bool) -> bool {
        self.hidden.get(argument).copied().unwrap_or(false) == is_hidden
    }
}

struct Reader<'a> {
    manifest: &'a Manifest,
    builder: ModuleBuilder,
    meta: Option<Meta>,
    known: HashMap<String, Known>,
    declarations: usize,
    ended: bool,
}

/// A term or a pattern on the stack.
struct Item {
    expr: ExprId,
    /// The constant that it applies, and to how many arguments.
    head: Option<(Known, usize)>,
}

/// A term with what its type says about hidden arguments, if it is a type.
struct Type {
    expr: ExprId,
    hidden: Rc<[bool]>,
}

impl Lines for Reader<'_> {
    type Line = Line;

    /// Lines have one declaration each.
    const MAX_LINE: u64 = 16 << 20;

    fn ended(&self) -> bool {
        self.ended
    }

    fn memory(&self) -> u64 {
        self.builder.memory() + 200 * self.known.len() as u64
    }

    fn line(&mut self, line: Line) -> Result<()> {
        // Destructured in full, so that no field can be forgotten.
        let Line { meta, data, function, end } = line;
        if self.meta.is_none() != meta.is_some() {
            return Err("the metadata has to come first, and only once".into());
        }
        match (meta, data, function, end) {
            (Some(meta), None, None, None) => self.meta = Some(self.meta(&meta)?),
            (None, Some(data), None, None) => {
                let decl = self.data(&data)?;
                self.declare(decl)?;
            }
            (None, None, Some(function), None) => {
                let decl = self.function(&function)?;
                self.declare(decl)?;
            }
            (None, None, None, Some(end)) => {
                if end.declarations != self.declarations {
                    return Err("declarations are missing".into());
                }
                self.ended = true;
            }
            _ => return Err("a line has to have one declaration".into()),
        }
        Ok(())
    }
}

impl Reader<'_> {
    fn meta(&self, meta: &MetaLine) -> Result<Meta> {
        let format = (meta.format.name.as_str(), meta.format.version.as_str());
        if format != FORMAT {
            return Err(format!("unknown format {} {}", format.0, format.1));
        }
        let (producer, version) = ("agda", &meta.agda);
        let commit = format!("v{version}");
        let revision = self.manifest.revision_of(producer, version, &commit);
        Ok(Meta {
            theory: self.manifest.theory.clone(),
            theory_revision: revision
                .ok_or_else(|| format!("no theory revision is defined for Agda {version}"))?,
            producer_name: producer.into(),
            producer_version: version.clone(),
            producer_commit: commit,
            source_format: format.0.into(),
            source_version: format.1.into(),
        })
    }

    fn part(&mut self, prefix: NameId, part: &str) -> Result<NameId> {
        let part = self.builder.string(part).map_err(text)?;
        self.builder.name(Name::Str(prefix, part)).map_err(text)
    }

    /// The name of something new.
    fn new_name(&mut self, name: &str) -> Result<NameId> {
        let parts: Vec<&str> = name.split('.').collect();
        if !is_equality(&parts) && !parts.iter().all(|part| AGDA.is_name(part)) {
            return Err(format!("the name {name:?} is not supported"));
        }
        if self.known.contains_key(name) {
            return Err(format!("`{name}` is declared twice"));
        }
        parts.into_iter().try_fold(NameId::ANONYMOUS, |prefix, part| self.part(prefix, part))
    }

    /// The name of a variable, which is only for readers.
    fn variable(&mut self, name: &str) -> Result<NameId> {
        match name {
            "_" => Ok(NameId::ANONYMOUS),
            _ if AGDA.is_name(name) => self.part(NameId::ANONYMOUS, name),
            _ => self.part(NameId::ANONYMOUS, "x"),
        }
    }

    fn know(&mut self, name: &str, id: NameId, ty: &Type, params: usize) {
        let known = Known { name: id, hidden: ty.hidden.clone(), params };
        self.known.insert(name.to_owned(), known);
    }

    /// Reads what the words leave on the stack.
    fn words(&mut self, words: &str) -> Result<Vec<ExprId>> {
        let mut stack: Vec<Item> = Vec::new();
        let mut words = words.split(' ');
        while let Some(word) = words.next() {
            let mut pop = || stack.pop().ok_or("a word has too few operands");
            let mut operand = || words.next().ok_or("a word has no operand");
            let mut head = None;
            let expr = match word {
                // After the last word there is a space.
                "" => continue,
                "v" => {
                    let index = operand()?;
                    Expr::BVar(index.parse().map_err(|_| format!("{index:?} is not an index"))?)
                }
                "c" => {
                    let name = operand()?;
                    let known = self.known.get(name);
                    let known = known.ok_or_else(|| format!("`{name}` is not declared yet"))?;
                    head = Some((known.clone(), 0));
                    Expr::Const(known.name, self.builder.levels(&[]).map_err(text)?)
                }
                "a" | "A" => {
                    let (argument, function) = (pop()?, pop()?);
                    let is_hidden = word == "A";
                    let fits = match &function.head {
                        Some((known, count)) => known.agrees(*count, is_hidden),
                        None => !is_hidden,
                    };
                    if !fits {
                        return Err("whether an argument is hidden is not clear from the \
                                    type of the function"
                            .into());
                    }
                    head = function.head.map(|(known, count)| (known, count + 1));
                    Expr::App(function.expr, argument.expr)
                }
                "p" | "P" => {
                    let (body, ty) = (pop()?.expr, pop()?.expr);
                    let name = operand()?;
                    let name = self.variable(name)?;
                    Expr::Pi { name, info: binder(word == "P"), ty, body }
                }
                _ => {
                    let node = match word {
                        "U" => Node::Level,
                        "z" => Node::Zero,
                        "s" => Node::Succ(pop()?.expr),
                        "m" => {
                            let (right, left) = (pop()?.expr, pop()?.expr);
                            Node::Max(left, right)
                        }
                        "S" => Node::Set(pop()?.expr),
                        "l" | "L" => Node::Lambda { is_hidden: word == "L", body: pop()?.expr },
                        "d" => Node::Dot(pop()?.expr),
                        "k" => {
                            let kinds = operand()?.strip_prefix('-').ok_or("there are no kinds")?;
                            let mut patterns = Vec::new();
                            for _ in 0..kinds.len() {
                                patterns.push(pop()?.expr);
                            }
                            patterns.reverse();
                            let constructor = pop()?;
                            let Some((known, 0)) = &constructor.head else {
                                return Err("a pattern has no constructor".into());
                            };
                            check_kinds(kinds, known, known.params)?;
                            Node::Constructor { constructor: constructor.expr, patterns }
                        }
                        _ => return Err(format!("unknown word {word:?}")),
                    };
                    let expr = self.builder.ext(node.node()).map_err(text)?;
                    stack.push(Item { expr, head: None });
                    continue;
                }
            };
            let expr = self.builder.expr(expr).map_err(text)?;
            stack.push(Item { expr, head });
        }
        Ok(stack.into_iter().map(|item| item.expr).collect())
    }

    fn term(&mut self, words: &str) -> Result<ExprId> {
        match self.words(words)?[..] {
            [term] => Ok(term),
            _ => Err("this is not one term".into()),
        }
    }

    fn ty(&mut self, words: &str) -> Result<Type> {
        let expr = self.term(words)?;
        let (mut rest, mut hidden) = (expr, Vec::new());
        while let Expr::Pi { info, body, .. } = self.builder.get(rest) {
            hidden.push(info != BinderInfo::Default);
            rest = body;
        }
        Ok(Type { expr, hidden: hidden.into() })
    }

    fn data(&mut self, data: &DataLine) -> Result<Decl> {
        let ty = self.ty(&data.ty)?;
        let name = self.new_name(&data.name)?;
        self.know(&data.name, name, &ty, 0);
        let count = |all: usize| {
            let rest = u32::try_from(all).ok().and_then(|all| all.checked_sub(data.params));
            rest.ok_or("there are more parameters than the type has")
        };
        let indices = count(ty.hidden.len())?;
        let mut ctors = Vec::new();
        let mut is_rec = false;
        for (index, ctor) in (0..).zip(&data.constructors) {
            let ty = self.ty(&ctor.ty)?;
            let id = self.new_name(&ctor.name)?;
            is_rec |= self.takes(ty.expr, name);
            self.know(&ctor.name, id, &ty, data.params as usize);
            ctors.push(Constructor {
                head: Head { name: id, level_params: Box::default(), ty: ty.expr },
                inductive: name,
                index,
                num_params: data.params,
                num_fields: count(ty.hidden.len())?,
                is_unsafe: false,
            });
        }
        let ty = InductiveType {
            head: Head { name, level_params: Box::default(), ty: ty.expr },
            num_params: data.params,
            num_indices: indices,
            num_nested: 0,
            is_rec,
            is_reflexive: false,
            is_unsafe: false,
            all: Box::default(),
            ctors: ctors.iter().map(|ctor| ctor.head.name).collect(),
        };
        Ok(Decl::Inductive(Box::new(InductiveBlock {
            types: Box::new([ty]),
            ctors: ctors.into(),
            recursors: Box::default(),
        })))
    }

    /// Whether a constructor of this type takes values of the type with this name. For
    /// arguments of other forms the audit refuses the type.
    fn takes(&self, ty: ExprId, name: NameId) -> bool {
        let mut rest = ty;
        while let Expr::Pi { ty, body, .. } = self.builder.get(rest) {
            if matches!(self.builder.get(ty), Expr::Const(other, _) if other == name) {
                return true;
            }
            rest = body;
        }
        false
    }

    fn function(&mut self, function: &FunctionLine) -> Result<Decl> {
        let ty = self.ty(&function.ty)?;
        let name = self.new_name(&function.name)?;
        self.know(&function.name, name, &ty, 0);
        let known = self.known[&function.name].clone();
        let clauses = (function.clauses.iter())
            .map(|clause| self.clause(clause, &known))
            .collect::<Result<_>>()?;
        Ok(Function { head: Head { name, level_params: Box::default(), ty: ty.expr }, clauses }
            .decl())
    }

    fn clause(&mut self, clause: &ClauseLine, function: &Known) -> Result<ExprId> {
        let patterns = self.words(&clause.patterns)?;
        if patterns.len() != clause.kinds.len() {
            return Err("a clause has other patterns than it says".into());
        }
        check_kinds(&clause.kinds, function, 0)?;
        let body = self.term(&clause.result)?;
        let node = Node::Clause { patterns, body }.node();
        let mut clause_expr = self.builder.ext(node).map_err(text)?;
        for variable in clause.variables.iter().rev() {
            let ty = self.term(&variable.ty)?;
            let name = self.variable(&variable.name)?;
            let lam = Expr::Lam { name, info: binder(variable.hidden), ty, body: clause_expr };
            clause_expr = self.builder.expr(lam).map_err(text)?;
        }
        Ok(clause_expr)
    }

    fn declare(&mut self, decl: Decl) -> Result<()> {
        self.builder.add_decl(decl).map_err(text)?;
        self.declarations += 1;
        Ok(())
    }
}

fn binder(is_hidden: bool) -> BinderInfo {
    if is_hidden { BinderInfo::Implicit } else { BinderInfo::Default }
}

/// Whether patterns are hidden has to follow from the type as well.
fn check_kinds(kinds: &str, known: &Known, skipped: usize) -> Result<()> {
    let fits = kinds.bytes().enumerate().all(|(index, kind)| match kind {
        b'v' | b'h' => known.agrees(skipped + index, kind == b'h'),
        _ => false,
    });
    if fits { Ok(()) } else { Err("a pattern is hidden where the type is not".into()) }
}
