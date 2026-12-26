use std::io::BufRead;

use llvtp_ir::{
    BinderInfo, Constructor, Decl, Expr, ExprId, ExtChild, Head, InductiveBlock, InductiveType,
    IrError, Level, LevelId, Limits, Meta, Module, ModuleBuilder, Name, NameId,
};
use llvtp_source::{ConstructorScan, ImportError, ImportErrorKind, Lines, get, push};
use llvtp_theory::Manifest;
use llvtp_theory::rocq::{Constant, Constraint, Fix, Match, Relation};

use crate::ndjson::{self, Line, Scope};

/// The only format that exists.
const FORMAT: (&str, &str) = ("rocq-export", "1.0");

type Result<T> = std::result::Result<T, ImportErrorKind>;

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
        scan: ConstructorScan::default(),
        universe_bytes: 0,
        declarations: 0,
        ended: false,
    };
    llvtp_source::read(&mut reader, limits, input)?;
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
    scan: ConstructorScan,
    /// Variable-length lists retained by heads beyond the builder's per-constant estimate.
    universe_bytes: u64,
    declarations: usize,
    ended: bool,
}

impl Lines for Reader<'_> {
    type Line = Line;

    /// Lines have one node or declaration each.
    const MAX_LINE: u64 = 1 << 20;

    fn ended(&self) -> bool {
        self.ended
    }

    fn memory(&self) -> u64 {
        let ids = self.names.len() + self.levels.len() + self.terms.len();
        (self.builder.memory() + 4 * ids as u64).saturating_add(self.universe_bytes)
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
            fix,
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
            fix.is_some(),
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
            let string = self.builder.string(&node.str)?;
            let name = self.builder.name(Name::Str(prefix, string))?;
            push(&mut self.names, id, name)?;
        } else if let Some(id) = level_id {
            let level = |id| get(&self.levels, id, "level");
            let level = match (succ, max, param) {
                (Some(of), _, _) => Level::Succ(level(of)?),
                (_, Some([left, right]), _) => Level::Max(level(left)?, level(right)?),
                (_, _, Some(name)) => Level::Param(get(&self.names, name, "name")?),
                _ => unreachable!("counted above"),
            };
            let level = self.builder.level(level)?;
            push(&mut self.levels, id, level)?;
        } else if let Some(id) = term_id {
            let term = if let Some(index) = bvar {
                self.builder.expr(Expr::BVar(index))?
            } else if let Some(level) = sort {
                self.builder.expr(Expr::Sort(self.level(level)?))?
            } else if let Some(ndjson::Const { name, us }) = constant {
                let levels = us.iter().map(|&id| self.level(id)).collect::<Result<Vec<_>>>()?;
                let levels = self.builder.levels(&levels)?;
                self.builder.expr(Expr::Const(self.name(name)?, levels))?
            } else if let Some(ndjson::App { function, arg }) = app {
                let app = Expr::App(self.term(function)?, self.term(arg)?);
                self.builder.expr(app)?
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
                self.builder.ext(matching.node())?
            } else if let Some(ndjson::Fix { ty, body, argument }) = fix {
                if body.binders != 1 {
                    return Err("a fixpoint has to have one variable for itself".into());
                }
                let fix = Fix { ty: self.term(ty)?, body: self.term(body.body)?, argument };
                self.builder.ext(fix.node())?
            } else {
                let is_lam = lam.is_some();
                let node = lam.or(pi).expect("counted above");
                let (name, ty) = (self.name(node.name)?, self.term(node.ty)?);
                let (info, body) = (BinderInfo::Default, self.term(node.body)?);
                self.builder.expr(if is_lam {
                    Expr::Lam { name, info, ty, body }
                } else {
                    Expr::Pi { name, info, ty, body }
                })?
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
}

impl Reader<'_> {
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
            return Err(ImportErrorKind::UnsupportedFormat {
                name: format.0.into(),
                version: format.1.into(),
            });
        }
        let (producer, version) = ("rocq", &meta.rocq.version);
        let commit = format!("vo-{}", meta.rocq.vo);
        let revision = self.manifest.revision_of(producer, version, &commit);
        Ok(Meta {
            theory: self.manifest.theory.clone(),
            theory_revision: revision.ok_or_else(|| {
                ImportErrorKind::UnknownProducer(format!("Rocq {version} ({commit})"))
            })?,
            producer_name: producer.into(),
            producer_version: version.clone(),
            producer_commit: commit,
            source_format: format.0.into(),
            source_version: format.1.into(),
        })
    }

    fn head(&mut self, name: u32, universes: &[u32], ty: u32, constructors: usize) -> Result<Head> {
        // The export has one list. The IR owns one copy per head, including the type.
        let copies = constructors as u64 + 1;
        let bytes = (universes.len() as u64)
            .saturating_mul(size_of::<NameId>() as u64)
            .saturating_mul(copies);
        let limit = self.builder.limits().memory;
        if bytes > limit.saturating_sub(self.memory()) {
            return Err(IrError::Limit { what: "memory", limit }.into());
        }
        self.universe_bytes += bytes;
        let level_params = universes.iter().map(|&id| self.name(id)).collect::<Result<_>>()?;
        Ok(Head { name: self.name(name)?, level_params, ty: self.term(ty)? })
    }

    fn def(&mut self, def: &ndjson::Def) -> Result<Decl> {
        let head = self.head(def.name, &def.universes, def.ty, 0)?;
        let constraint = |(left, relation, right): &ndjson::Constraint| {
            let relation = match relation.as_str() {
                "<" => Relation::Less,
                "<=" => Relation::LessOrEqual,
                other => return Err(format!("unknown relation {other:?}").into()),
            };
            Ok(Constraint { left: self.level(*left)?, relation, right: self.level(*right)? })
        };
        let constant = Constant {
            head,
            value: self.term(def.value)?,
            is_opaque: def.opaque,
            constraints: def.constraints.iter().map(constraint).collect::<Result<_>>()?,
        };
        constant.decl(&mut self.builder).map_err(Into::into)
    }

    fn inductive(&mut self, inductive: &ndjson::Inductive) -> Result<Decl> {
        let head = self.head(
            inductive.name,
            &inductive.universes,
            inductive.ty,
            inductive.constructors.len(),
        )?;
        let ctors = (0..)
            .zip(&inductive.constructors)
            .map(|(index, ctor)| {
                Ok(Constructor {
                    head: Head {
                        name: self.name(ctor.name)?,
                        level_params: head.level_params.clone(),
                        ty: self.term(ctor.ty)?,
                    },
                    inductive: head.name,
                    index,
                    num_params: inductive.params,
                    num_fields: ctor.fields,
                    is_unsafe: false,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let ty = InductiveType {
            num_params: inductive.params,
            num_indices: inductive.indices,
            num_nested: 0,
            is_rec: self.scan.is_recursive(
                &self.builder,
                head.name,
                ctors.iter().map(|c| c.head.ty),
            )?,
            is_reflexive: false,
            is_unsafe: false,
            all: Box::default(),
            ctors: ctors.iter().map(|ctor| ctor.head.name).collect(),
            head,
        };
        Ok(Decl::Inductive(Box::new(InductiveBlock {
            types: Box::new([ty]),
            ctors: ctors.into(),
            recursors: Box::default(),
        })))
    }

    fn declare(&mut self, decl: Decl) -> Result<()> {
        self.builder.add_decl(decl)?;
        self.declarations += 1;
        Ok(())
    }
}
