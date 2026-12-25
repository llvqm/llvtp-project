use std::fmt;
use std::io::{self, BufRead, Read};

use llvtp_ir::{
    BinderInfo, Constructor, Decl, Expr, ExprId, ExtChild, Head, InductiveBlock, InductiveType,
    IrError, Level, LevelId, Limits, Meta, Module, ModuleBuilder, Name, NameId,
};
use llvtp_theory::Manifest;
use llvtp_theory::rocq::{Constant, Constraint, Match, Relation};

use crate::ndjson::{self, Line, Scope};

/// The only format that exists.
const FORMAT: (&str, &str) = ("rocq-export", "0.1");

/// Longest line. Lines have one node or declaration each.
const MAX_LINE: u64 = 1 << 20;

/// Why an export could not be read, and where.
#[derive(Debug)]
pub struct ImportError {
    pub line: u64,
    pub message: String,
}

impl fmt::Display for ImportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for ImportError {}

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
        names: vec![NameId::ANONYMOUS],
        levels: vec![LevelId::ZERO],
        terms: Vec::new(),
        declarations: 0,
        ended: false,
    };
    let mut line = 0;
    reader.read(input, limits, &mut line).map_err(|message| ImportError { line, message })?;
    let meta = reader.meta.expect("checked at the end");
    Ok(reader.builder.finish(meta))
}

struct Reader<'a> {
    manifest: &'a Manifest,
    builder: ModuleBuilder,
    meta: Option<Meta>,
    /// By identifier in the export, which are consecutive.
    names: Vec<NameId>,
    levels: Vec<LevelId>,
    terms: Vec<ExprId>,
    declarations: usize,
    ended: bool,
}

fn next_line(input: &mut impl BufRead, buffer: &mut Vec<u8>) -> io::Result<bool> {
    buffer.clear();
    Ok(input.take(MAX_LINE + 1).read_until(b'\n', buffer)? > 0)
}

fn get<T: Copy>(table: &[T], id: u32, what: &str) -> Result<T> {
    table.get(id as usize).copied().ok_or_else(|| format!("{what} {id} is not defined yet"))
}

impl Reader<'_> {
    fn read(&mut self, mut input: impl BufRead, limits: &Limits, line: &mut u64) -> Result<()> {
        let mut buffer = Vec::new();
        loop {
            *line += 1;
            if !next_line(&mut input, &mut buffer).map_err(|error| error.to_string())? {
                break;
            }
            if buffer.pop() != Some(b'\n') {
                return Err("the line is too long or has no end".into());
            }
            if self.ended {
                return Err("there is something after the end".into());
            }
            let record = serde_json::from_slice(&buffer).map_err(|error| error.to_string())?;
            self.line(record)?;
            let ids = self.names.len() + self.levels.len() + self.terms.len();
            if self.builder.memory() + 4 * ids as u64 > limits.memory {
                return Err(text(IrError::Limit { what: "memory", limit: limits.memory }));
            }
        }
        if self.ended { Ok(()) } else { Err("the export is not complete".into()) }
    }

    fn line(&mut self, line: Line) -> Result<()> {
        // Destructured in full, so that no field can be forgotten.
        let Line {
            name_id,
            level_id,
            term_id,
            str,
            succ,
            max,
            param,
            bvar,
            sort,
            constant,
            app,
            lam,
            pi,
            matching,
            meta,
            def,
            inductive,
            end,
        } = line;
        let ids = [name_id, level_id, term_id].iter().flatten().count();
        let names = usize::from(str.is_some());
        let levels = [succ.is_some(), max.is_some(), param.is_some()];
        let terms = [
            bvar.is_some(),
            sort.is_some(),
            constant.is_some(),
            app.is_some(),
            lam.is_some(),
            pi.is_some(),
            matching.is_some(),
        ];
        let others = [meta.is_some(), def.is_some(), inductive.is_some(), end.is_some()];
        let count = |present: &[bool]| present.iter().filter(|&&present| present).count();
        let (levels, terms, others) = (count(&levels), count(&terms), count(&others));
        let fits = names + levels + terms + others == 1
            && ids + others == 1
            && names == usize::from(name_id.is_some())
            && levels == usize::from(level_id.is_some())
            && terms == usize::from(term_id.is_some());
        if !fits {
            return Err("a line has to have one identifier and one node, or a declaration".into());
        }
        if self.meta.is_none() != meta.is_some() {
            return Err("the metadata has to come first, and only once".into());
        }

        if let Some(meta) = meta {
            self.meta = Some(self.meta(&meta)?);
        } else if let (Some(id), Some(node)) = (name_id, str) {
            let prefix = get(&self.names, node.pre, "name")?;
            let string = self.builder.string(&node.str).map_err(text)?;
            let name = self.builder.name(Name::Str(prefix, string)).map_err(text)?;
            push(&mut self.names, id, name)?;
        } else if let Some(id) = level_id {
            let level = |id| get(&self.levels, id, "level");
            let level = match (succ, max, param) {
                (Some(of), _, _) => Level::Succ(level(of)?),
                (_, Some([left, right]), _) => Level::Max(level(left)?, level(right)?),
                (_, _, Some(name)) => Level::Param(get(&self.names, name, "name")?),
                _ => unreachable!("counted above"),
            };
            let level = self.builder.level(level).map_err(text)?;
            push(&mut self.levels, id, level)?;
        } else if let Some(id) = term_id {
            let term = if let Some(index) = bvar {
                self.builder.expr(Expr::BVar(index)).map_err(text)?
            } else if let Some(level) = sort {
                self.builder.expr(Expr::Sort(self.level(level)?)).map_err(text)?
            } else if let Some(ndjson::Const { name, us }) = constant {
                let levels = us.iter().map(|&id| self.level(id)).collect::<Result<Vec<_>>>()?;
                let levels = self.builder.levels(&levels).map_err(text)?;
                self.builder.expr(Expr::Const(self.name(name)?, levels)).map_err(text)?
            } else if let Some(ndjson::App { function, arg }) = app {
                let app = Expr::App(self.term(function)?, self.term(arg)?);
                self.builder.expr(app).map_err(text)?
            } else if let Some(ndjson::Match { ty, result, value, branches }) = matching {
                let matching = Match {
                    ty: self.term(ty)?,
                    result: self.scope(&result)?,
                    value: self.term(value)?,
                    branches: branches
                        .iter()
                        .map(|branch| self.scope(branch))
                        .collect::<Result<_>>()?,
                };
                self.builder.ext(matching.node()).map_err(text)?
            } else {
                let is_lam = lam.is_some();
                let node = lam.or(pi).expect("counted above");
                let (name, ty) = (self.name(node.name)?, self.term(node.ty)?);
                let (info, body) = (BinderInfo::Default, self.term(node.body)?);
                self.builder
                    .expr(if is_lam {
                        Expr::Lam { name, info, ty, body }
                    } else {
                        Expr::Pi { name, info, ty, body }
                    })
                    .map_err(text)?
            };
            push(&mut self.terms, id, term)?;
        } else if let Some(def) = def {
            let decl = self.def(&def)?;
            self.declare(decl)?;
        } else if let Some(inductive) = inductive {
            let decl = self.inductive(&inductive)?;
            self.declare(decl)?;
        } else if let Some(end) = end {
            if end.declarations != self.declarations {
                return Err("declarations are missing".into());
            }
            self.ended = true;
        }
        Ok(())
    }

    fn name(&self, id: u32) -> Result<NameId> {
        get(&self.names, id, "name")
    }

    fn level(&self, id: u32) -> Result<LevelId> {
        get(&self.levels, id, "level")
    }

    fn term(&self, id: u32) -> Result<ExprId> {
        get(&self.terms, id, "term")
    }

    fn scope(&self, scope: &Scope) -> Result<ExtChild> {
        Ok(ExtChild { binders: scope.binders, expr: self.term(scope.body)? })
    }

    fn meta(&self, meta: &ndjson::Meta) -> Result<Meta> {
        let format = (meta.format.name.as_str(), meta.format.version.as_str());
        if format != FORMAT {
            return Err(format!("unknown format {} {}", format.0, format.1));
        }
        let (producer, version) = ("rocq", &meta.rocq.version);
        let commit = format!("vo-{}", meta.rocq.vo);
        let revision = self.manifest.revision_of(producer, version, &commit);
        Ok(Meta {
            theory: self.manifest.theory.clone(),
            theory_revision: revision.ok_or_else(|| {
                format!("no theory revision is defined for Rocq {version} ({commit})")
            })?,
            producer_name: producer.into(),
            producer_version: version.clone(),
            producer_commit: commit,
            source_format: format.0.into(),
            source_version: format.1.into(),
        })
    }

    fn head(&self, name: u32, universes: &[u32], ty: u32) -> Result<Head> {
        let level_params = universes.iter().map(|&id| self.name(id)).collect::<Result<_>>()?;
        Ok(Head { name: self.name(name)?, level_params, ty: self.term(ty)? })
    }

    fn def(&mut self, def: &ndjson::Def) -> Result<Decl> {
        let constraint = |(left, relation, right): &ndjson::Constraint| {
            let relation = match relation.as_str() {
                "<" => Relation::Less,
                "<=" => Relation::LessOrEqual,
                other => return Err(format!("unknown relation {other:?}")),
            };
            Ok(Constraint { left: self.level(*left)?, relation, right: self.level(*right)? })
        };
        let constant = Constant {
            head: self.head(def.name, &def.universes, def.ty)?,
            value: self.term(def.value)?,
            is_opaque: def.opaque,
            constraints: def.constraints.iter().map(constraint).collect::<Result<_>>()?,
        };
        constant.decl(&mut self.builder).map_err(text)
    }

    fn inductive(&self, inductive: &ndjson::Inductive) -> Result<Decl> {
        let head = self.head(inductive.name, &inductive.universes, inductive.ty)?;
        let ctors = (0..)
            .zip(&inductive.constructors)
            .map(|(index, ctor)| {
                Ok(Constructor {
                    head: self.head(ctor.name, &inductive.universes, ctor.ty)?,
                    inductive: head.name,
                    index,
                    num_params: inductive.params,
                    num_fields: ctor.fields,
                    is_unsafe: false,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let ty = InductiveType {
            head,
            num_params: inductive.params,
            num_indices: inductive.indices,
            num_nested: 0,
            is_rec: false,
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

    fn declare(&mut self, decl: Decl) -> Result<()> {
        self.builder.add_decl(decl).map_err(text)?;
        self.declarations += 1;
        Ok(())
    }
}

/// Identifiers are given in order, so that each means only one thing.
fn push<T>(table: &mut Vec<T>, id: u32, entry: T) -> Result<()> {
    if id as usize != table.len() {
        return Err(format!("expected identifier {}, found {id}", table.len()));
    }
    table.push(entry);
    Ok(())
}
