use std::collections::HashMap;

use llvtp_ir::{BinderInfo, Decl, Expr, ExprId, Head, InductiveBlock, Module, ModuleDigests};
use llvtp_source::{Draft, EmitError, EmitSource, Source, Text, cannot};
use llvtp_theory::agda::{Function, Node};

use crate::names::{AGDA, STANDARD, path};
use crate::visibility::Visibility;

type Result<T> = std::result::Result<T, EmitError>;

/// What uses of a constant need to know.
#[derive(Debug)]
struct Known {
    /// How the file refers to it.
    short: String,
    /// Which arguments are hidden, as far as the type shows it.
    hidden: Vec<bool>,
    /// The parameters and the other arguments, if it is a constructor.
    ctor: Option<(usize, usize)>,
}

/// Writes modules as Agda source.
#[derive(Debug, Default)]
pub struct Emitter {
    known: HashMap<String, Known>,
    draft: Draft,
    visibility: Visibility,
}

impl Emitter {
    pub fn new() -> Self {
        Self::default()
    }

    fn decl(&mut self, module: &Module, decl: &Decl, name: &str) -> Result<()> {
        let Some((library, short)) = name.rsplit_once('.') else {
            return cannot("it is not in a library");
        };
        let is_standard = library == STANDARD;
        if !is_standard {
            // These files are Agda's own, or LLVTP's. Not all file systems tell apart small
            // and capital letters.
            let first = library.split('.').next().unwrap_or_default();
            let taken = ["Agda", "LlvtpExport", "LlvtpRun"];
            if taken.iter().any(|taken| taken.eq_ignore_ascii_case(first)) {
                return cannot(format!("a library cannot be called `{library}`"));
            }
            self.draft.belongs(library)?;
            self.draft.reserve(short);
        }
        match decl {
            Decl::Inductive(block) => {
                let [ty] = &*block.types else { return cannot("mutual data types") };
                let shown = if is_standard { name } else { short };
                self.know(module, &ty.head, shown.into(), None)?;
                for ctor in &block.ctors {
                    let full = path(module, ctor.head.name)?;
                    let Some(own) = full.strip_prefix(name).and_then(|own| own.strip_prefix('.'))
                    else {
                        return cannot(format!("the constructor `{full}` is not named after it"));
                    };
                    let fields = (ctor.num_params as usize, ctor.num_fields as usize);
                    self.know(module, &ctor.head, format!("{shown}.{own}"), Some(fields))?;
                    if !is_standard {
                        AGDA.check(own)?;
                        self.draft.reserve(own);
                    }
                }
                if is_standard { Ok(()) } else { self.data(module, block, short) }
            }
            Decl::Ext(ext) => {
                if is_standard {
                    return cannot("Agda's library has no such definition");
                }
                let Some(function) = Function::read(ext) else {
                    return cannot("it does not have the form of the theory");
                };
                self.know(module, &function.head, short.into(), None)?;
                if let [clause] = &*function.clauses
                    && let Expr::Ext(id) = module.expr(*clause)
                    && let Some(Node::Clause { patterns, body }) = Node::read(module.ext(id))
                    && patterns.is_empty()
                {
                    self.visibility.aliases.insert(function.head.name, body);
                }
                self.function(module, &function, name, short)
            }
            _ => cannot(format!("{} declarations", decl.kind())),
        }
    }

    fn know(
        &mut self,
        module: &Module,
        head: &Head,
        short: String,
        ctor: Option<(usize, usize)>,
    ) -> Result<()> {
        let hidden =
            self.visibility.arguments(head.ty, |id| module.expr(id)).map_err(
                |error| match error {
                    llvtp_ir::IrError::Limit { .. } => EmitError::Limit(error.to_string()),
                    _ => EmitError::Unsupported(error.to_string()),
                },
            )?;
        self.draft.spend(hidden.len())?;
        self.known.insert(path(module, head.name)?, Known { short, hidden, ctor });
        Ok(())
    }

    fn writer<'a>(&'a mut self, module: &'a Module) -> Writer<'a> {
        Writer { known: &self.known, text: self.draft.text(module, &AGDA) }
    }

    fn data(&mut self, module: &Module, block: &InductiveBlock, short: &str) -> Result<()> {
        let ty = &block.types[0];
        if ty.num_indices != 0 {
            return cannot("data types with indices");
        }
        let mut writer = self.writer(module);
        writer.text.put(&format!("\ndata {short}"))?;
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
        writer.text.put(" where\n")?;
        for ctor in &block.ctors {
            let full = path(module, ctor.head.name)?;
            let own = full.rsplit('.').next().unwrap_or_default();
            writer.text.put(&format!("  {own} : "))?;
            let body = writer.text.constructor_body(ctor, &domains, BinderInfo::Implicit)?;
            writer.term(body)?;
            writer.text.put("\n")?;
        }
        Ok(())
    }

    fn function(
        &mut self,
        module: &Module,
        function: &Function,
        name: &str,
        short: &str,
    ) -> Result<()> {
        let mut writer = self.writer(module);
        writer.text.put(&format!("\n{short} : "))?;
        writer.term(function.head.ty)?;
        writer.text.put("\n")?;
        for &clause in &function.clauses {
            writer.text.put(short)?;
            writer.clause(clause, name)?;
            writer.text.put("\n")?;
        }
        Ok(())
    }
}

impl EmitSource for Emitter {
    fn module(&mut self, module: &Module, digests: &ModuleDigests) -> Result<()> {
        self.visibility.aliases.clear();
        for id in module.decl_ids() {
            let decl = module.decl(id);
            let name = path(module, decl.name())?;
            let in_decl = |error: EmitError| error.in_declaration(&name);
            self.decl(module, decl, &name).map_err(in_decl)?;
            self.draft.declared(name, digests.decl(id).semantic_closure);
        }
        Ok(())
    }

    fn memory(&self) -> u64 {
        self.draft.memory() + 200 * self.known.len() as u64 + self.visibility.memory()
    }

    fn finish(self: Box<Self>) -> Result<Source> {
        self.draft.finish(|library| {
            // Everything is written with its full name. With `--no-import-sorts`, not
            // even `Set` means anything by itself.
            format!(
                "{{-# OPTIONS --safe --without-K --double-check --no-import-sorts -W error #-}}\n\
                 -- Written by LLVTP.\nmodule {library} where\n\
                 import Agda.Primitive\nimport {STANDARD}\n"
            )
        })
    }
}

struct Writer<'a> {
    known: &'a HashMap<String, Known>,
    text: Text<'a>,
}

impl<'a> Writer<'a> {
    /// Writes a term so that it needs no parentheses around it.
    fn term(&mut self, id: ExprId) -> Result<()> {
        self.text.enter()?;
        let module = self.text.module;
        match module.expr(id) {
            Expr::BVar(index) => {
                let name = self.text.variable(index)?;
                self.text.put(&name)?;
            }
            Expr::Const(..) => {
                let known = self.constant(id)?;
                self.text.put(&known.short)?;
            }
            Expr::App(..) => {
                let (head, arguments) = self.text.spine(id);
                let hidden = match module.expr(head) {
                    Expr::Const(..) => &*self.constant(head)?.hidden,
                    _ => &[],
                };
                self.text.put("(")?;
                self.term(head)?;
                for (argument, at) in arguments.into_iter().zip(0..) {
                    let is_hidden = hidden.get(at).copied().unwrap_or(false);
                    self.text.put(if is_hidden { " {" } else { " " })?;
                    self.term(argument)?;
                    self.text.put(if is_hidden { "}" } else { "" })?;
                }
                self.text.put(")")?;
            }
            Expr::Pi { name, info, ty, body } => {
                let name = match self.text.stored_name(name)?.map(str::to_owned) {
                    Some(name) => {
                        AGDA.check(&name)?;
                        Some(self.text.fresh(&name)?)
                    }
                    None => None,
                };
                let (open, close) = if is_hidden(info) { ("{", "}") } else { ("(", ")") };
                let shown = name.as_deref().unwrap_or("_");
                self.text.put(&format!("({open}{shown} : "))?;
                self.term(ty)?;
                self.text.put(&format!("{close} -> "))?;
                let len = self.text.bind([name]);
                self.term(body)?;
                self.text.unbind(len);
                self.text.put(")")?;
            }
            Expr::Ext(ext) => match Node::read(module.ext(ext)) {
                Some(Node::Level) => self.text.put("Agda.Primitive.Level")?,
                Some(Node::Zero) => self.text.put("Agda.Primitive.lzero")?,
                Some(Node::Succ(level)) => self.call("Agda.Primitive.lsuc", &[level])?,
                Some(Node::Max(left, right)) => {
                    self.call("Agda.Primitive._⊔_", &[left, right])?;
                }
                Some(Node::Set(level)) => self.call("Agda.Primitive.Set", &[level])?,
                Some(Node::Lambda { is_hidden, body }) => {
                    let name = self.text.fresh("x")?;
                    let shown = if is_hidden { format!("{{{name}}}") } else { name.clone() };
                    self.text.put(&format!("(\\ {shown} -> "))?;
                    let len = self.text.bind([Some(name)]);
                    self.term(body)?;
                    self.text.unbind(len);
                    self.text.put(")")?;
                }
                _ => return cannot("an extension is not a term"),
            },
            Expr::Lam { .. }
            | Expr::Sort(_)
            | Expr::Let { .. }
            | Expr::NatLit(_)
            | Expr::StrLit(_)
            | Expr::Proj { .. } => return cannot("the theory has no such terms"),
        }
        self.text.leave();
        Ok(())
    }

    fn call(&mut self, function: &str, arguments: &[ExprId]) -> Result<()> {
        self.text.put(&format!("({function}"))?;
        for &argument in arguments {
            self.text.put(" ")?;
            self.term(argument)?;
        }
        self.text.put(")")
    }

    fn constant(&mut self, id: ExprId) -> Result<&'a Known> {
        let all = self.known;
        let Expr::Const(name, levels) = self.text.module.expr(id) else {
            return cannot("this is not a constant");
        };
        if !self.text.module.level_list(levels).is_empty() {
            return cannot("the theory has no universe arguments");
        }
        let name = path(self.text.module, name)?;
        self.text.spend(name.len())?;
        match all.get(&name) {
            Some(known) => Ok(known),
            None => cannot(format!("`{name}` is not known")),
        }
    }

    /// Writes what comes after the name of the function in one of its clauses.
    fn clause(&mut self, clause: ExprId, function: &str) -> Result<()> {
        let module = self.text.module;
        // The types of the variables follow from the patterns. That they are the same is
        // seen when the result is compared.
        let (mut rest, mut names) = (clause, Vec::new());
        while let Expr::Lam { name, body, .. } = module.expr(rest) {
            // Many clauses can share the same variables.
            self.text.spend(1)?;
            let name = self.text.stored_name(name)?.unwrap_or("x").to_owned();
            AGDA.check(&name)?;
            let name = self.text.fresh(&name)?;
            // Each has to be there for the next one to differ.
            names.push(self.text.bind([Some(name)]));
            rest = body;
        }
        let node = match module.expr(rest) {
            Expr::Ext(ext) => Node::read(module.ext(ext)),
            _ => None,
        };
        let Some(Node::Clause { patterns, body }) = node else {
            return cannot("a clause does not have the form of the theory");
        };
        let known = self.known;
        let hidden = &known[function].hidden;
        self.patterns(&patterns, hidden)?;
        self.text.put(" = ")?;
        self.term(body)?;
        self.text.unbind(names.first().copied().unwrap_or(0));
        Ok(())
    }

    fn patterns(&mut self, patterns: &[ExprId], hidden: &[bool]) -> Result<()> {
        for (&pattern, at) in patterns.iter().zip(0..) {
            let is_hidden = hidden.get(at).copied().unwrap_or(false);
            self.text.put(if is_hidden { " {" } else { " " })?;
            self.pattern(pattern)?;
            self.text.put(if is_hidden { "}" } else { "" })?;
        }
        Ok(())
    }

    fn pattern(&mut self, id: ExprId) -> Result<()> {
        self.text.enter()?;
        let module = self.text.module;
        let node = match module.expr(id) {
            Expr::BVar(index) => {
                let name = self.text.variable(index)?;
                self.text.put(&name)?;
                self.text.leave();
                return Ok(());
            }
            Expr::Ext(ext) => Node::read(module.ext(ext)),
            _ => None,
        };
        match node {
            Some(Node::Dot(value)) => {
                self.text.put(".(")?;
                self.term(value)?;
                self.text.put(")")?;
            }
            Some(Node::Constructor { constructor, patterns }) => {
                let known = self.constant(constructor)?;
                let Some((params, fields)) = known.ctor else {
                    return cannot("a pattern has no constructor");
                };
                if patterns.len() != fields {
                    return cannot("a pattern does not fit its constructor");
                }
                self.text.put(&format!("({}", known.short))?;
                self.patterns(&patterns, known.hidden.get(params..).unwrap_or(&[]))?;
                self.text.put(")")?;
            }
            _ => return cannot("a pattern does not have the form of the theory"),
        }
        self.text.leave();
        Ok(())
    }
}

fn is_hidden(info: BinderInfo) -> bool {
    info != BinderInfo::Default
}
