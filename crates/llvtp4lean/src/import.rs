use std::fmt;
use std::io::{self, BufRead, Read as _};

use llvtp_ir::{
    BinderInfo, Constructor, Decl, Expr, ExprId, Head, Hints, InductiveBlock, InductiveType,
    IrError, Level, LevelId, Limits, Meta, Module, ModuleBuilder, Name, NameId, QuotKind, Recursor,
    RecursorRule, Safety,
};
use llvtp_theory::Manifest;

use crate::SOURCE_FORMAT;
use crate::ndjson::{self, Payload, Record, Space};

/// Longest accepted line. The longest one in Lean's own `Init` has 3.5 kB.
const MAX_LINE: u64 = 64 << 20;

/// An export that could not be imported.
#[derive(Debug)]
pub struct ImportError {
    /// Line in the export, counted from 1.
    pub line: u64,
    pub kind: ImportErrorKind,
}

#[derive(Debug)]
#[non_exhaustive]
pub enum ImportErrorKind {
    Io(io::Error),
    /// The input ends without a line break, so it may have been cut off.
    Unterminated,
    LineTooLong,
    /// Not a record of the supported format.
    Record(String),
    UnsupportedFormat {
        version: String,
    },
    /// No theory revision is defined for this Lean release.
    UnknownProducer {
        version: String,
        commit: String,
    },
    /// An identifier that does not follow the previous one, or that refers to
    /// something not yet defined.
    BadId {
        space: &'static str,
        id: u32,
    },
    Ir(IrError),
}

impl fmt::Display for ImportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: ", self.line)?;
        match &self.kind {
            ImportErrorKind::Io(error) => write!(f, "{error}"),
            ImportErrorKind::Unterminated => write!(f, "the export ends in the middle of a line"),
            ImportErrorKind::LineTooLong => write!(f, "line longer than {MAX_LINE} bytes"),
            ImportErrorKind::Record(message) => write!(f, "{message}"),
            ImportErrorKind::UnsupportedFormat { version } => {
                write!(f, "unsupported export format {version}")
            }
            ImportErrorKind::UnknownProducer { version, commit } => {
                write!(f, "no theory revision is defined for Lean {version} ({commit})")
            }
            ImportErrorKind::BadId { space, id } => write!(f, "unexpected {space} identifier {id}"),
            ImportErrorKind::Ir(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for ImportError {}

impl From<IrError> for ImportErrorKind {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

impl From<io::Error> for ImportErrorKind {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

type Result<T, E = ImportErrorKind> = std::result::Result<T, E>;

/// Imports a whole export.
///
/// A complete record at the end of a truncated export cannot be told from the
/// real end, because the format has no trailer. Name the constants you rely on
/// when checking to notice missing ones.
pub fn import(
    mut input: impl BufRead,
    manifest: &Manifest,
    limits: &Limits,
) -> Result<Module, ImportError> {
    let mut line = 0;
    let mut buffer = Vec::new();
    let mut importer = Importer::new(manifest, limits);
    loop {
        line += 1;
        let more = read_line(&mut input, &mut buffer).and_then(|more| {
            if more {
                importer.record(&buffer)?;
            }
            Ok(more)
        });
        match more {
            Ok(true) => {}
            Ok(false) => break,
            Err(kind) => return Err(ImportError { line, kind }),
        }
    }
    let Some(meta) = importer.meta else {
        let kind = ImportErrorKind::Record("the export is empty".into());
        return Err(ImportError { line, kind });
    };
    Ok(importer.builder.finish(meta))
}

/// Reads one line without its line break. Returns `false` at the end.
fn read_line(input: &mut impl BufRead, buffer: &mut Vec<u8>) -> Result<bool> {
    buffer.clear();
    input.take(MAX_LINE + 1).read_until(b'\n', buffer)?;
    if buffer.is_empty() {
        return Ok(false);
    }
    if buffer.pop() == Some(b'\n') {
        return Ok(true);
    }
    let too_long = buffer.len() as u64 >= MAX_LINE;
    Err(if too_long { ImportErrorKind::LineTooLong } else { ImportErrorKind::Unterminated })
}

struct Importer<'a> {
    manifest: &'a Manifest,
    builder: ModuleBuilder,
    meta: Option<Meta>,
    names: Vec<NameId>,
    levels: Vec<LevelId>,
    exprs: Vec<ExprId>,
}

fn resolve<T: Copy>(space: &'static str, table: &[T], id: u32) -> Result<T> {
    table.get(id as usize).copied().ok_or(ImportErrorKind::BadId { space, id })
}

impl<'a> Importer<'a> {
    fn new(manifest: &'a Manifest, limits: &Limits) -> Self {
        Self {
            manifest,
            builder: ModuleBuilder::new(limits.clone()),
            meta: None,
            // Identifier 0 is predefined for names and levels.
            names: vec![NameId::ANONYMOUS],
            levels: vec![LevelId::ZERO],
            exprs: Vec::new(),
        }
    }

    fn name(&self, id: u32) -> Result<NameId> {
        resolve("name", &self.names, id)
    }

    fn level(&self, id: u32) -> Result<LevelId> {
        resolve("level", &self.levels, id)
    }

    fn expr(&self, id: u32) -> Result<ExprId> {
        resolve("term", &self.exprs, id)
    }

    fn name_list(&self, ids: &[u32]) -> Result<Box<[NameId]>> {
        ids.iter().map(|&id| self.name(id)).collect()
    }

    fn head(&self, name: u32, level_params: &[u32], ty: u32) -> Result<Head> {
        Ok(Head {
            name: self.name(name)?,
            level_params: self.name_list(level_params)?,
            ty: self.expr(ty)?,
        })
    }

    fn record(&mut self, line: &[u8]) -> Result<()> {
        let record: Record<'_> = serde_json::from_slice(line)
            .map_err(|error| ImportErrorKind::Record(error.to_string()))?;
        if let Payload::Meta(meta) = &record.payload {
            let first = self.meta.is_none() && record.id.is_none();
            if !first {
                return Err(ImportErrorKind::Record("unexpected metadata record".into()));
            }
            self.meta = Some(self.metadata(meta)?);
            return Ok(());
        }
        if self.meta.is_none() {
            return Err(ImportErrorKind::Record("the first record is not metadata".into()));
        }
        match record.id {
            Some((Space::Name, id)) => {
                let name = self.read_name(record.payload)?;
                let name = self.builder.name(name)?;
                define("name", &mut self.names, id, name)
            }
            Some((Space::Level, id)) => {
                let level = self.read_level(&record.payload)?;
                let level = self.builder.level(level)?;
                define("level", &mut self.levels, id, level)
            }
            Some((Space::Expr, id)) => {
                let expr = self.read_expr(&record.payload)?;
                let expr = self.builder.expr(expr)?;
                define("term", &mut self.exprs, id, expr)
            }
            None => {
                let decl = self.read_decl(record.payload)?;
                self.builder.add_decl(decl)?;
                Ok(())
            }
        }
    }

    fn metadata(&self, meta: &ndjson::Meta) -> Result<Meta> {
        let format = &meta.format.version;
        if !format.starts_with("3.1.") {
            return Err(ImportErrorKind::UnsupportedFormat { version: format.clone() });
        }
        let (version, commit) = (&meta.lean.version, &meta.lean.githash);
        let revision = self.manifest.revision_of("lean", version, commit).ok_or_else(|| {
            ImportErrorKind::UnknownProducer { version: version.clone(), commit: commit.clone() }
        })?;
        Ok(Meta {
            theory: self.manifest.theory.clone(),
            theory_revision: revision.number,
            producer_name: "lean".into(),
            producer_version: version.clone(),
            producer_commit: commit.clone(),
            source_format: SOURCE_FORMAT.into(),
            source_version: format.clone(),
        })
    }

    fn read_name(&mut self, payload: Payload<'_>) -> Result<Name> {
        Ok(match payload {
            Payload::Str(name) => Name::Str(self.name(name.pre)?, self.builder.string(&name.str)?),
            Payload::Num(name) => Name::Num(self.name(name.pre)?, name.i),
            _ => return Err(mismatch("name")),
        })
    }

    fn read_level(&self, payload: &Payload<'_>) -> Result<Level> {
        Ok(match *payload {
            Payload::Succ(of) => Level::Succ(self.level(of)?),
            Payload::Max([left, right]) => Level::Max(self.level(left)?, self.level(right)?),
            Payload::IMax([left, right]) => Level::IMax(self.level(left)?, self.level(right)?),
            Payload::Param(name) => Level::Param(self.name(name)?),
            _ => return Err(mismatch("level")),
        })
    }

    fn read_expr(&mut self, payload: &Payload<'_>) -> Result<Expr> {
        let info = |info| match info {
            ndjson::BinderInfo::Default => BinderInfo::Default,
            ndjson::BinderInfo::Implicit => BinderInfo::Implicit,
            ndjson::BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
            ndjson::BinderInfo::InstImplicit => BinderInfo::InstImplicit,
        };
        Ok(match payload {
            Payload::BVar(index) => Expr::BVar(*index),
            Payload::Sort(level) => Expr::Sort(self.level(*level)?),
            Payload::Const(constant) => {
                let levels: Vec<LevelId> =
                    constant.us.iter().map(|&id| self.level(id)).collect::<Result<_>>()?;
                Expr::Const(self.name(constant.name)?, self.builder.levels(&levels)?)
            }
            Payload::App(app) => Expr::App(self.expr(app.function)?, self.expr(app.arg)?),
            Payload::Lam(binder) => Expr::Lam {
                name: self.name(binder.name)?,
                info: info(binder.binder_info),
                ty: self.expr(binder.ty)?,
                body: self.expr(binder.body)?,
            },
            Payload::ForallE(binder) => Expr::Pi {
                name: self.name(binder.name)?,
                info: info(binder.binder_info),
                ty: self.expr(binder.ty)?,
                body: self.expr(binder.body)?,
            },
            Payload::LetE(binding) => Expr::Let {
                name: self.name(binding.name)?,
                nondep: binding.nondep,
                ty: self.expr(binding.ty)?,
                value: self.expr(binding.value)?,
                body: self.expr(binding.body)?,
            },
            Payload::Proj(proj) => Expr::Proj {
                type_name: self.name(proj.type_name)?,
                index: proj.idx,
                value: self.expr(proj.value)?,
            },
            Payload::NatVal(digits) => Expr::NatLit(self.builder.string(digits)?),
            Payload::StrVal(string) => Expr::StrLit(self.builder.string(string)?),
            _ => return Err(mismatch("term")),
        })
    }

    fn read_decl(&self, payload: Payload<'_>) -> Result<Decl> {
        Ok(match payload {
            Payload::Axiom(decl) => Decl::Axiom {
                head: self.head(decl.name, &decl.level_params, decl.ty)?,
                is_unsafe: decl.is_unsafe,
            },
            Payload::Def(decl) => Decl::Definition {
                head: self.head(decl.name, &decl.level_params, decl.ty)?,
                value: self.expr(decl.value)?,
                hints: match decl.hints {
                    ndjson::Hints::Opaque => Hints::Opaque,
                    ndjson::Hints::Abbrev => Hints::Abbrev,
                    ndjson::Hints::Regular(height) => Hints::Regular(height),
                },
                safety: match decl.safety {
                    ndjson::Safety::Safe => Safety::Safe,
                    ndjson::Safety::Unsafe => Safety::Unsafe,
                    ndjson::Safety::Partial => Safety::Partial,
                },
                all: self.name_list(&decl.all)?,
            },
            Payload::Thm(decl) => Decl::Theorem {
                head: self.head(decl.name, &decl.level_params, decl.ty)?,
                value: self.expr(decl.value)?,
                all: self.name_list(&decl.all)?,
            },
            Payload::Opaque(decl) => Decl::Opaque {
                head: self.head(decl.name, &decl.level_params, decl.ty)?,
                value: self.expr(decl.value)?,
                is_unsafe: decl.is_unsafe,
                all: self.name_list(&decl.all)?,
            },
            Payload::Quot(decl) => Decl::Quot {
                head: self.head(decl.name, &decl.level_params, decl.ty)?,
                kind: match decl.kind {
                    ndjson::QuotKind::Type => QuotKind::Type,
                    ndjson::QuotKind::Ctor => QuotKind::Ctor,
                    ndjson::QuotKind::Lift => QuotKind::Lift,
                    ndjson::QuotKind::Ind => QuotKind::Ind,
                },
            },
            Payload::Inductive(block) => Decl::Inductive(Box::new(self.read_inductive(&block)?)),
            _ => return Err(ImportErrorKind::Record("record without identifier".into())),
        })
    }

    fn read_inductive(&self, block: &ndjson::Inductive) -> Result<InductiveBlock> {
        let types = (block.types.iter())
            .map(|ty| {
                Ok(InductiveType {
                    head: self.head(ty.name, &ty.level_params, ty.ty)?,
                    num_params: ty.num_params,
                    num_indices: ty.num_indices,
                    num_nested: ty.num_nested,
                    is_rec: ty.is_rec,
                    is_reflexive: ty.is_reflexive,
                    is_unsafe: ty.is_unsafe,
                    all: self.name_list(&ty.all)?,
                    ctors: self.name_list(&ty.ctors)?,
                })
            })
            .collect::<Result<_>>()?;
        let ctors = (block.ctors.iter())
            .map(|ctor| {
                Ok(Constructor {
                    head: self.head(ctor.name, &ctor.level_params, ctor.ty)?,
                    inductive: self.name(ctor.induct)?,
                    index: ctor.cidx,
                    num_params: ctor.num_params,
                    num_fields: ctor.num_fields,
                    is_unsafe: ctor.is_unsafe,
                })
            })
            .collect::<Result<_>>()?;
        let recursors = (block.recs.iter())
            .map(|rec| {
                Ok(Recursor {
                    head: self.head(rec.name, &rec.level_params, rec.ty)?,
                    num_params: rec.num_params,
                    num_indices: rec.num_indices,
                    num_motives: rec.num_motives,
                    num_minors: rec.num_minors,
                    k: rec.k,
                    is_unsafe: rec.is_unsafe,
                    all: self.name_list(&rec.all)?,
                    rules: (rec.rules.iter())
                        .map(|rule| {
                            Ok(RecursorRule {
                                ctor: self.name(rule.ctor)?,
                                num_fields: rule.nfields,
                                rhs: self.expr(rule.rhs)?,
                            })
                        })
                        .collect::<Result<_>>()?,
                })
            })
            .collect::<Result<_>>()?;
        Ok(InductiveBlock { types, ctors, recursors })
    }
}

fn mismatch(space: &str) -> ImportErrorKind {
    ImportErrorKind::Record(format!("the payload does not define a {space}"))
}

/// Records what an identifier stands for. Identifiers count up from the first.
fn define<T>(space: &'static str, table: &mut Vec<T>, id: u32, value: T) -> Result<()> {
    if id as usize != table.len() {
        return Err(ImportErrorKind::BadId { space, id });
    }
    table.push(value);
    Ok(())
}
