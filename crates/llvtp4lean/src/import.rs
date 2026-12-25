use std::collections::HashMap;
use std::fmt;
use std::io::{self, BufRead, Read as _};

use llvtp_ir::{
    BinderInfo, ClosedTerm, Constructor, Decl, Digest, Expr, ExprId, Head, Hints, InductiveBlock,
    InductiveType, IrError, Level, LevelId, LevelsId, Library, Limits, LinkedId, Meta, Module,
    ModuleBuilder, ModuleDigests, Name, NameId, QuotKind, Recursor, RecursorRule, Safety,
    is_numeral, shorten,
};
use llvtp_theory::Manifest;

use crate::SOURCE_FORMAT;
use crate::ndjson::{self, Payload, Space};
use crate::spill::{Record, Spill, Strings};

/// Longest accepted line. The longest one in Lean's own library has 0.2 MB.
const MAX_LINE: u64 = 64 << 20;

/// How often memory is compared with its limit, in lines and in bytes. Lines can be
/// long, so it takes both.
const LINES_PER_CHECK: u32 = 4096;
const BYTES_PER_CHECK: usize = 1 << 20;

/// Number of terms at which a module is closed by default.
pub const MODULE_TERMS: usize = 1 << 18;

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
    /// A constant is declared differently in the modules given as a base.
    Conflict {
        constant: String,
    },
    Ir(IrError),
}

impl fmt::Display for ImportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: ", self.line)?;
        match &self.kind {
            ImportErrorKind::Io(error) => write!(f, "{error}"),
            ImportErrorKind::Unterminated => write!(f, "the last line is incomplete"),
            ImportErrorKind::LineTooLong => write!(f, "line is longer than {MAX_LINE} bytes"),
            ImportErrorKind::Record(message) => write!(f, "{message}"),
            ImportErrorKind::UnsupportedFormat { version } => {
                write!(f, "unsupported export format {version}")
            }
            ImportErrorKind::UnknownProducer { version, commit } => {
                write!(f, "no theory revision is defined for Lean {version} ({commit})")
            }
            ImportErrorKind::BadId { space, id } => write!(f, "unexpected {space} identifier {id}"),
            ImportErrorKind::Conflict { constant } => {
                write!(f, "`{constant}` is declared differently in an earlier module")
            }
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

/// A module made from an export. It has been linked.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Imported {
    pub module: Module,
    pub digests: ModuleDigests,
    /// Number of the first declaration in the library.
    pub first: LinkedId,
}

/// Turns an export into modules, holding one of them in memory at a time.
///
/// A module ends with the declaration at which it has `module_terms` different
/// terms, so the same declarations are always divided the same way. The terms
/// of the export itself are kept in a temporary file as far as necessary.
///
/// Constants that the library already has are not stored again, and the new
/// ones refer to those of the library. They must agree in everything that others
/// can rely on, which leaves out two things that depend on what else is in an
/// export:
///
/// - Binder names. Lean's exporter shares terms that differ only in these.
/// - Proofs of theorems. Lean proves lemmas such as `Nat.repeat.eq_def` again
///   in each module that needs them. It keeps one proof when it imports several
///   and requires equal statements, as is done here.
///
/// A complete record at the end of a truncated export cannot be told from the
/// real end, because the format has no trailer. Name the constants you rely on
/// when checking to notice missing ones.
pub struct Importer<'a, R> {
    manifest: &'a Manifest,
    limits: Limits,
    module_terms: usize,
    input: R,
    line: u64,
    /// Lines and bytes since memory was last compared with its limit.
    unchecked: (u32, usize),
    buffer: Vec<u8>,
    meta: Option<Meta>,
    export: Export,
    /// Size of the library before the first module.
    base: Option<usize>,
    /// Which declarations of the base the export has repeated.
    repeated: Vec<bool>,
    /// Declarations for the next module.
    fresh: Draft,
    /// Declarations to be compared with the base.
    known: Draft,
    yielded: bool,
    done: bool,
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

impl<'a, R: BufRead> Importer<'a, R> {
    pub fn new(manifest: &'a Manifest, limits: Limits, module_terms: usize, input: R) -> Self {
        Self {
            manifest,
            module_terms: module_terms.max(1),
            input,
            line: 0,
            unchecked: (0, 0),
            buffer: Vec::new(),
            meta: None,
            export: Export::new(cache_size(&limits)),
            base: None,
            repeated: Vec::new(),
            fresh: Draft::new(&limits),
            known: Draft::new(&limits),
            limits,
            yielded: false,
            done: false,
        }
    }

    /// Reads up to the end of the next module and links it. Returns `None`
    /// after the last one; there is always at least one, which may be empty.
    /// `library` must be the same each time. After an error the importer and
    /// the modules it returned are of no use.
    pub fn next_module(&mut self, library: &mut Library) -> Result<Option<Imported>, ImportError> {
        self.advance(library).map_err(|kind| {
            self.done = true;
            ImportError { line: self.line, kind }
        })
    }

    fn advance(&mut self, library: &mut Library) -> Result<Option<Imported>> {
        if self.done {
            return Ok(None);
        }
        let base = *self.base.get_or_insert(library.len());
        self.repeated.resize(base, false);
        loop {
            self.line += 1;
            if !read_line(&mut self.input, &mut self.buffer)? {
                break;
            }
            self.record(library)?;
            self.unchecked.0 += 1;
            self.unchecked.1 += self.buffer.len();
            if self.unchecked.0 >= LINES_PER_CHECK || self.unchecked.1 >= BYTES_PER_CHECK {
                self.unchecked = (0, 0);
                self.check_memory(library)?;
            }
            if self.known.builder.term_count() >= self.module_terms {
                self.compare(library)?;
            }
            if self.fresh.builder.term_count() >= self.module_terms {
                return self.finish(library).map(Some);
            }
        }
        if self.meta.is_none() {
            return Err(ImportErrorKind::Record("the export is empty".into()));
        }
        self.compare(library)?;
        self.done = true;
        if self.yielded && self.fresh.is_empty() {
            return Ok(None);
        }
        self.finish(library).map(Some)
    }

    /// Approximate memory in use, in bytes, without the library.
    pub fn memory(&self) -> u64 {
        let drafts = self.fresh.memory() + self.known.memory();
        self.export.memory() + drafts + self.buffer.capacity() as u64
    }

    fn check_memory(&self, library: &Library) -> Result<()> {
        if library.memory() + self.memory() > self.limits.memory {
            let limit = self.limits.memory;
            return Err(IrError::Limit { what: "memory", limit }.into());
        }
        Ok(())
    }

    /// Finishes a draft and computes its digests.
    fn close(&mut self, known: bool) -> Result<(Module, ModuleDigests)> {
        let empty = Draft::new(&self.limits);
        let draft = std::mem::replace(if known { &mut self.known } else { &mut self.fresh }, empty);
        let meta = self.meta.clone().expect("declarations come after the metadata");
        let builder = draft.builder;
        let module = builder.finish(meta);
        let digests = ModuleDigests::compute(&module, &self.limits)?;
        Ok((module, digests))
    }

    fn finish(&mut self, library: &mut Library) -> Result<Imported> {
        self.check_memory(library)?;
        let (module, digests) = self.close(false)?;
        let first = library.link(&module, &digests, &self.limits)?;
        self.yielded = true;
        Ok(Imported { module, digests, first })
    }

    /// Compares repeated declarations with those of the base. What they mention
    /// is compared by name only, because it is repeated itself.
    fn compare(&mut self, library: &Library) -> Result<()> {
        if self.known.is_empty() {
            return Ok(());
        }
        self.check_memory(library)?;
        let (module, digests) = self.close(true)?;
        for id in module.decl_ids() {
            let decl = module.decl(id);
            let found = library.find(digests.name(decl.name()));
            if found.map(|found| library.interface(found)) != Some(digests.interface(id)) {
                let constant = module.short_name(decl.name());
                return Err(ImportErrorKind::Conflict { constant });
            }
        }
        Ok(())
    }

    fn record(&mut self, library: &Library) -> Result<()> {
        let record = parse(&self.buffer)?;
        if self.export.define(self.manifest, &mut self.meta, &record, &self.limits)? {
            return Ok(());
        }
        let base = self.base.expect("set before the first record");
        let introduced = introduced(&record.payload)?;
        let mut found = Vec::with_capacity(introduced.len());
        for &name in &introduced {
            let digest = self.export.digest(name)?;
            found.push(library.find(&digest).filter(|id| id.index() < base));
        }
        // All of the declaration's constants are in one declaration of
        // the base, or none is anywhere.
        let known = found[0];
        if found.iter().any(|&id| id != known) {
            let constant = self.export.display(introduced[0]);
            return Err(ImportErrorKind::Conflict { constant });
        }
        if let Some(known) = known
            && std::mem::replace(&mut self.repeated[known.index()], true)
        {
            let constant = self.export.display(introduced[0]);
            return Err(IrError::DuplicateConstant { constant }.into());
        }
        let draft = if known.is_some() { &mut self.known } else { &mut self.fresh };
        let mut own = introduced.clone();
        own.sort_unstable();
        let mut translator = Translator {
            export: &mut self.export,
            library,
            draft,
            own: &own,
            proofs: known.is_none(),
        };
        let decl = translator.decl(&record.payload)?;
        match draft.builder.add_decl(decl) {
            // It uses something that the base does not have.
            Err(IrError::UnknownConstant { .. }) if known.is_some() => {
                let constant = self.export.display(introduced[0]);
                Err(ImportErrorKind::Conflict { constant })
            }
            added => added.map(drop).map_err(Into::into),
        }
    }
}

fn parse(line: &[u8]) -> Result<ndjson::Record<'_>> {
    serde_json::from_slice(line).map_err(|error| ImportErrorKind::Record(error.to_string()))
}

/// Reads a single term. It is written like an export that has no declarations,
/// and the last term in it is the one that is meant.
pub fn read_term(
    manifest: &Manifest,
    limits: &Limits,
    mut input: impl BufRead,
) -> Result<ClosedTerm, ImportError> {
    let mut line = 0;
    let mut read = || {
        let (mut export, mut meta) = (Export::new(cache_size(limits)), None);
        let mut buffer = Vec::new();
        loop {
            line += 1;
            if !read_line(&mut input, &mut buffer)? {
                break;
            }
            if !export.define(manifest, &mut meta, &parse(&buffer)?, limits)? {
                let message = "a term is expected, not a declaration";
                return Err(ImportErrorKind::Record(message.into()));
            }
            within("memory", export.memory(), limits.memory)?;
        }
        let meta = meta.ok_or_else(|| ImportErrorKind::Record("the export is empty".into()))?;
        let last = export.exprs.len().checked_sub(1);
        let last = last.ok_or_else(|| ImportErrorKind::Record("there is no term".into()))?;
        let (library, mut draft) = (Library::new(), Draft::new(limits));
        let mut translator = Translator {
            export: &mut export,
            library: &library,
            draft: &mut draft,
            own: &[],
            proofs: true,
        };
        let term = translator.expr(last)?;
        Ok(draft.builder.finish_term(meta, term)?)
    };
    read().map_err(|kind| ImportError { line, kind })
}

/// A sixteenth of the memory, but no more than 256 MB, for terms of the export.
pub(crate) fn cache_size(limits: &Limits) -> u64 {
    (limits.memory / 16).min(256 << 20)
}

fn metadata(manifest: &Manifest, meta: &ndjson::Meta) -> Result<Meta> {
    let format = &meta.format.version;
    if !format.starts_with("3.1.") {
        return Err(ImportErrorKind::UnsupportedFormat { version: format.clone() });
    }
    let (version, commit) = (&meta.lean.version, &meta.lean.githash);
    let revision = manifest.revision_of("lean", version, commit).ok_or_else(|| {
        ImportErrorKind::UnknownProducer { version: version.clone(), commit: commit.clone() }
    })?;
    Ok(Meta {
        theory: manifest.theory.clone(),
        theory_revision: revision,
        producer_name: "lean".into(),
        producer_version: version.clone(),
        producer_commit: commit.clone(),
        source_format: SOURCE_FORMAT.into(),
        source_version: format.clone(),
    })
}

/// Names of the constants that a declaration introduces, its own first.
fn introduced(payload: &Payload<'_>) -> Result<Vec<u32>> {
    Ok(match payload {
        Payload::Axiom(decl) => vec![decl.name],
        Payload::Def(decl) => vec![decl.name],
        Payload::Thm(decl) => vec![decl.name],
        Payload::Opaque(decl) => vec![decl.name],
        Payload::Quot(decl) => vec![decl.name],
        Payload::Inductive(block) => {
            let names: Vec<u32> = (block.types.iter().map(|ty| ty.name))
                .chain(block.ctors.iter().map(|ctor| ctor.name))
                .chain(block.recs.iter().map(|rec| rec.name))
                .collect();
            if names.is_empty() {
                return Err(ImportErrorKind::Record("inductive block without types".into()));
            }
            names
        }
        _ => return Err(ImportErrorKind::Record("record without identifier".into())),
    })
}

fn mismatch(space: &str) -> ImportErrorKind {
    ImportErrorKind::Record(format!("the payload does not define a {space}"))
}

#[derive(Debug, Clone, Copy)]
enum GivenName {
    Anonymous,
    Str { prefix: u32, string: u32 },
    Num { prefix: u32, number: u64 },
}

#[derive(Debug, Clone, Copy)]
enum GivenLevel {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

mod tag {
    pub const BVAR: u32 = 0;
    pub const SORT: u32 = 1;
    pub const CONST: u32 = 2;
    pub const APP: u32 = 3;
    pub const LAM: u32 = 4;
    pub const PI: u32 = 5;
    pub const LET: u32 = 6;
    pub const NAT: u32 = 7;
    pub const STR: u32 = 8;
    pub const PROJ: u32 = 9;
}

/// The tables of the export, under its own identifiers. Every reference in
/// them has been checked to point backwards.
#[derive(Debug)]
struct Export {
    strings: Strings,
    names: Vec<GivenName>,
    name_digests: Vec<Digest>,
    levels: Vec<GivenLevel>,
    lists: Vec<Box<[u32]>>,
    list_ids: HashMap<Box<[u32]>, u32>,
    exprs: Spill,
}

/// Identifiers count up from the first.
fn follows(space: &'static str, id: u32, len: usize) -> Result<()> {
    if id as usize != len || id == u32::MAX {
        return Err(ImportErrorKind::BadId { space, id });
    }
    Ok(())
}

fn defined(space: &'static str, id: u32, len: usize) -> Result<u32> {
    if (id as usize) < len { Ok(id) } else { Err(ImportErrorKind::BadId { space, id }) }
}

fn within(what: &'static str, count: u64, limit: u64) -> Result<()> {
    if count > limit { Err(IrError::Limit { what, limit }.into()) } else { Ok(()) }
}

impl Export {
    fn new(cache: u64) -> Self {
        Self {
            strings: Strings::default(),
            // Identifier 0 is predefined for names and levels.
            names: vec![GivenName::Anonymous],
            name_digests: vec![Digest::anonymous()],
            levels: vec![GivenLevel::Zero],
            lists: Vec::new(),
            list_ids: HashMap::new(),
            exprs: Spill::new(cache),
        }
    }

    fn memory(&self) -> u64 {
        let names = self.names.capacity() * size_of::<GivenName>()
            + self.name_digests.capacity() * size_of::<Digest>();
        let levels = self.levels.capacity() * size_of::<GivenLevel>();
        // Lists are few and short; both copies and the hash table count.
        let lists: usize = self.lists.iter().map(|list| 2 * size_of_val(&**list) + 80).sum();
        self.strings.memory() + self.exprs.memory() + (names + levels + lists) as u64
    }

    fn name(&self, id: u32) -> Result<u32> {
        defined("name", id, self.names.len())
    }

    fn level(&self, id: u32) -> Result<u32> {
        defined("level", id, self.levels.len())
    }

    fn expr(&self, id: u32) -> Result<u32> {
        defined("term", id, self.exprs.len() as usize)
    }

    fn digest(&self, name: u32) -> Result<Digest> {
        Ok(self.name_digests[self.name(name)? as usize])
    }

    fn string(&mut self, string: &str) -> u32 {
        self.strings.push(string)
    }

    /// Takes in a record that is not a declaration, and says whether it was one.
    fn define(
        &mut self,
        manifest: &Manifest,
        meta: &mut Option<Meta>,
        record: &ndjson::Record<'_>,
        limits: &Limits,
    ) -> Result<bool> {
        if let Payload::Meta(given) = &record.payload {
            if meta.is_some() || record.id.is_some() {
                return Err(ImportErrorKind::Record("unexpected metadata record".into()));
            }
            *meta = Some(metadata(manifest, given)?);
            return Ok(true);
        }
        if meta.is_none() {
            return Err(ImportErrorKind::Record("the first record is not metadata".into()));
        }
        match record.id {
            Some((Space::Name, id)) => self.add_name(id, &record.payload, limits)?,
            Some((Space::Level, id)) => self.add_level(id, &record.payload, limits)?,
            Some((Space::Expr, id)) => self.add_expr(id, &record.payload)?,
            None => return Ok(false),
        }
        Ok(true)
    }

    /// A readable form for messages about names not in any module yet. Nothing limits
    /// their length so far, so this shows only the end of a long one.
    fn display(&self, name: u32) -> String {
        let mut parts: Vec<String> = Vec::new();
        let (mut current, mut len) = (name, 0);
        while len <= 1000 {
            current = match self.names[current as usize] {
                GivenName::Anonymous => break,
                GivenName::Str { prefix, string } => {
                    parts.push(shorten(self.strings.get(string)).into_owned());
                    prefix
                }
                GivenName::Num { prefix, number } => {
                    parts.push(number.to_string());
                    prefix
                }
            };
            len += parts.last().map_or(0, String::len) + 1;
        }
        parts.reverse();
        shorten(&parts.join(".")).into_owned()
    }

    fn add_name(&mut self, id: u32, payload: &Payload<'_>, limits: &Limits) -> Result<()> {
        let (name, digest) = match payload {
            Payload::Str(name) => {
                let prefix = self.name(name.pre)?;
                let digest = self.name_digests[prefix as usize].child(&name.str);
                let text = (self.strings.text_len() + name.str.len()) as u64;
                within("string bytes", text, limits.string_bytes)?;
                (GivenName::Str { prefix, string: self.string(&name.str) }, digest)
            }
            Payload::Num(name) => {
                let prefix = self.name(name.pre)?;
                let digest = self.name_digests[prefix as usize].numbered_child(name.i);
                (GivenName::Num { prefix, number: name.i }, digest)
            }
            _ => return Err(mismatch("name")),
        };
        follows("name", id, self.names.len())?;
        self.names.push(name);
        self.name_digests.push(digest);
        Ok(())
    }

    fn add_level(&mut self, id: u32, payload: &Payload<'_>, limits: &Limits) -> Result<()> {
        let level = match *payload {
            Payload::Succ(of) => GivenLevel::Succ(self.level(of)?),
            Payload::Max([left, right]) => GivenLevel::Max(self.level(left)?, self.level(right)?),
            Payload::IMax([left, right]) => GivenLevel::IMax(self.level(left)?, self.level(right)?),
            Payload::Param(name) => GivenLevel::Param(self.name(name)?),
            _ => return Err(mismatch("level")),
        };
        follows("level", id, self.levels.len())?;
        within("levels", self.levels.len() as u64, limits.symbols.into())?;
        self.levels.push(level);
        Ok(())
    }

    fn add_expr(&mut self, id: u32, payload: &Payload<'_>) -> Result<()> {
        let binder = |tag: u32, binder: &ndjson::Binder| -> Result<Record> {
            let info = match binder.binder_info {
                ndjson::BinderInfo::Default => 0,
                ndjson::BinderInfo::Implicit => 1,
                ndjson::BinderInfo::StrictImplicit => 2,
                ndjson::BinderInfo::InstImplicit => 3,
            };
            let name = self.name(binder.name)?;
            Ok([tag, name, self.expr(binder.ty)?, self.expr(binder.body)?, info])
        };
        let record = match payload {
            // The builder counts up to one more than the largest index.
            Payload::BVar(u32::MAX) => {
                return Err(ImportErrorKind::Record("variable index out of range".into()));
            }
            Payload::BVar(index) => [tag::BVAR, *index, 0, 0, 0],
            Payload::Sort(level) => [tag::SORT, self.level(*level)?, 0, 0, 0],
            Payload::Const(constant) => {
                constant.us.iter().try_for_each(|&id| self.level(id).map(drop))?;
                let name = self.name(constant.name)?;
                let list = match self.list_ids.get(&constant.us[..]) {
                    Some(&list) => list,
                    None => {
                        let list = self.lists.len() as u32;
                        self.lists.push(constant.us[..].into());
                        self.list_ids.insert(constant.us[..].into(), list);
                        list
                    }
                };
                [tag::CONST, name, list, 0, 0]
            }
            Payload::App(app) => [tag::APP, self.expr(app.function)?, self.expr(app.arg)?, 0, 0],
            Payload::Lam(given) => binder(tag::LAM, given)?,
            Payload::ForallE(given) => binder(tag::PI, given)?,
            Payload::LetE(given) => {
                let tag = tag::LET | u32::from(given.nondep) << 8;
                let (ty, value) = (self.expr(given.ty)?, self.expr(given.value)?);
                [tag, self.name(given.name)?, ty, value, self.expr(given.body)?]
            }
            Payload::NatVal(digits) => {
                if !is_numeral(digits) {
                    let detail = digits.chars().take(40).collect();
                    return Err(IrError::Invalid { what: "numeral", detail }.into());
                }
                [tag::NAT, self.string(digits), 0, 0, 0]
            }
            Payload::StrVal(string) => [tag::STR, self.string(string), 0, 0, 0],
            Payload::Proj(proj) => {
                let (name, value) = (self.name(proj.type_name)?, self.expr(proj.value)?);
                [tag::PROJ, name, proj.idx, value, 0]
            }
            _ => return Err(mismatch("term")),
        };
        follows("term", id, self.exprs.len() as usize)?;
        Ok(self.exprs.push(record)?)
    }
}

/// A module under construction, with the parts of the export it contains.
#[derive(Debug)]
struct Draft {
    builder: ModuleBuilder,
    names: HashMap<u32, NameId>,
    levels: HashMap<u32, LevelId>,
    lists: HashMap<u32, LevelsId>,
    exprs: HashMap<u32, ExprId>,
}

impl Draft {
    fn new(limits: &Limits) -> Self {
        Self {
            builder: ModuleBuilder::new(limits.clone()),
            names: HashMap::from([(0, NameId::ANONYMOUS)]),
            levels: HashMap::from([(0, LevelId::ZERO)]),
            lists: HashMap::new(),
            exprs: HashMap::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.builder.is_empty()
    }

    fn memory(&self) -> u64 {
        // Included for terms in the builder's own estimate.
        let symbols = self.names.capacity() + self.levels.capacity() + self.lists.capacity();
        self.builder.memory() + 12 * symbols as u64
    }
}

/// Copies declarations with all their terms from the export into a draft.
struct Translator<'a> {
    export: &'a mut Export,
    library: &'a Library,
    draft: &'a mut Draft,
    /// Constants that the declaration itself introduces, sorted.
    own: &'a [u32],
    /// Whether proofs matter. If not, statements take their place.
    proofs: bool,
}

impl Translator<'_> {
    fn name(&mut self, id: u32) -> Result<NameId> {
        let mut chain = vec![self.export.name(id)?];
        while let Some(&current) = chain.last() {
            if self.draft.names.contains_key(&current) {
                chain.pop();
                continue;
            }
            let at = |draft: &Draft, prefix: u32| draft.names.get(&prefix).copied();
            let name = match self.export.names[current as usize] {
                GivenName::Anonymous => Name::Anonymous,
                GivenName::Str { prefix, string } => match at(self.draft, prefix) {
                    Some(prefix) => {
                        let string = self.export.strings.get(string);
                        Name::Str(prefix, self.draft.builder.string(string)?)
                    }
                    None => {
                        chain.push(prefix);
                        continue;
                    }
                },
                GivenName::Num { prefix, number } => match at(self.draft, prefix) {
                    Some(prefix) => Name::Num(prefix, number),
                    None => {
                        chain.push(prefix);
                        continue;
                    }
                },
            };
            let name = self.draft.builder.name(name)?;
            self.draft.names.insert(current, name);
        }
        Ok(self.draft.names[&id])
    }

    fn level(&mut self, id: u32) -> Result<LevelId> {
        let mut stack = vec![id];
        while let Some(&current) = stack.last() {
            if self.draft.levels.contains_key(&current) {
                stack.pop();
                continue;
            }
            let at = |id: u32| self.draft.levels.get(&id).copied();
            let level = match self.export.levels[current as usize] {
                GivenLevel::Zero => Some(Level::Zero),
                GivenLevel::Succ(of) => at(of).map(Level::Succ),
                GivenLevel::Max(left, right) => {
                    at(left).zip(at(right)).map(|(left, right)| Level::Max(left, right))
                }
                GivenLevel::IMax(left, right) => {
                    at(left).zip(at(right)).map(|(left, right)| Level::IMax(left, right))
                }
                GivenLevel::Param(name) => Some(Level::Param(self.name(name)?)),
            };
            let Some(level) = level else {
                match self.export.levels[current as usize] {
                    GivenLevel::Succ(of) => stack.push(of),
                    GivenLevel::Max(left, right) | GivenLevel::IMax(left, right) => {
                        stack.extend([left, right]);
                    }
                    GivenLevel::Zero | GivenLevel::Param(_) => unreachable!("has no children"),
                }
                continue;
            };
            let level = self.draft.builder.level(level)?;
            self.draft.levels.insert(current, level);
        }
        Ok(self.draft.levels[&id])
    }

    fn level_list(&mut self, id: u32) -> Result<LevelsId> {
        if let Some(&list) = self.draft.lists.get(&id) {
            return Ok(list);
        }
        let given = self.export.lists[id as usize].clone();
        let levels: Vec<LevelId> = given.iter().map(|&id| self.level(id)).collect::<Result<_>>()?;
        let list = self.draft.builder.levels(&levels)?;
        self.draft.lists.insert(id, list);
        Ok(list)
    }

    /// The name of a constant that a term mentions. A constant from an earlier
    /// module becomes an import. An unknown one is left for the builder to
    /// report.
    fn constant(&mut self, id: u32) -> Result<NameId> {
        let name = self.name(id)?;
        if self.own.binary_search(&id).is_err()
            && !self.draft.builder.knows(name)
            && let Some(found) = self.library.find(&self.export.name_digests[id as usize])
        {
            self.draft.builder.import(name, self.library.key(found))?;
        }
        Ok(name)
    }

    fn expr(&mut self, id: u32) -> Result<ExprId> {
        let mut stack = vec![self.export.expr(id)?];
        while let Some(&current) = stack.last() {
            if self.draft.exprs.contains_key(&current) {
                stack.pop();
                continue;
            }
            let record = self.export.exprs.get(current)?;
            let [_, _, b, c, d] = record;
            let children: &[u32] = match record[0] & 0xff {
                tag::APP => &record[1..3],
                tag::LAM | tag::PI => &record[2..4],
                tag::LET => &[b, c, d],
                tag::PROJ => &record[3..4],
                _ => &[],
            };
            let before = stack.len();
            // Reversed, so that the first child is translated first.
            let missing = children.iter().rev().filter(|id| !self.draft.exprs.contains_key(id));
            stack.extend(missing);
            if stack.len() > before {
                continue;
            }
            let expr = self.node(record)?;
            let expr = self.draft.builder.expr(expr)?;
            self.draft.exprs.insert(current, expr);
        }
        Ok(self.draft.exprs[&id])
    }

    /// Translates a node whose children have been translated.
    fn node(&mut self, [head, a, b, c, d]: Record) -> Result<Expr> {
        let at = |draft: &Draft, id: u32| draft.exprs[&id];
        let info = |code| match code {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            _ => BinderInfo::InstImplicit,
        };
        Ok(match head & 0xff {
            tag::BVAR => Expr::BVar(a),
            tag::SORT => Expr::Sort(self.level(a)?),
            tag::CONST => Expr::Const(self.constant(a)?, self.level_list(b)?),
            tag::APP => Expr::App(at(self.draft, a), at(self.draft, b)),
            tag::LAM => {
                let name = self.name(a)?;
                Expr::Lam { name, info: info(d), ty: at(self.draft, b), body: at(self.draft, c) }
            }
            tag::PI => {
                let name = self.name(a)?;
                Expr::Pi { name, info: info(d), ty: at(self.draft, b), body: at(self.draft, c) }
            }
            tag::LET => Expr::Let {
                name: self.name(a)?,
                nondep: head >> 8 != 0,
                ty: at(self.draft, b),
                value: at(self.draft, c),
                body: at(self.draft, d),
            },
            tag::NAT => Expr::NatLit(self.draft.builder.string(self.export.strings.get(a))?),
            tag::STR => Expr::StrLit(self.draft.builder.string(self.export.strings.get(a))?),
            tag::PROJ => {
                Expr::Proj { type_name: self.constant(a)?, index: b, value: at(self.draft, c) }
            }
            tag => unreachable!("tag {tag} is never written"),
        })
    }

    fn name_list(&mut self, ids: &[u32]) -> Result<Box<[NameId]>> {
        ids.iter().map(|&id| self.name(id)).collect()
    }

    fn head(&mut self, name: u32, level_params: &[u32], ty: u32) -> Result<Head> {
        Ok(Head {
            name: self.name(name)?,
            level_params: self.name_list(level_params)?,
            ty: self.expr(ty)?,
        })
    }

    fn decl(&mut self, payload: &Payload<'_>) -> Result<Decl> {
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
                value: self.expr(if self.proofs { decl.value } else { decl.ty })?,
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
            Payload::Inductive(block) => Decl::Inductive(Box::new(self.inductive(block)?)),
            _ => return Err(ImportErrorKind::Record("record without identifier".into())),
        })
    }

    fn inductive(&mut self, block: &ndjson::Inductive) -> Result<InductiveBlock> {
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
