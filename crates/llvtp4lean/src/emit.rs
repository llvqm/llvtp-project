use std::collections::HashMap;
use std::convert::Infallible;
use std::fmt;
use std::hash::{BuildHasher, Hash, RandomState};
use std::io::{self, Write};

use llvtp_ir::{
    BinderInfo, ClosedTerm, Decl, Expr, ExprId, Head, Hints, InductiveBlock, Level, Limits, Meta,
    Module, Name, NameId, QuotKind, Safety,
};

use crate::SOURCE_FORMAT;
use crate::import::cache_size;
use crate::spill::{IdTable, Record, Spill, Strings};

#[derive(Debug)]
#[non_exhaustive]
pub enum EmitError {
    Io(io::Error),
    /// The module was not imported from this format.
    ForeignSource {
        format: String,
    },
    /// The modules have different theory revisions or versions of the format.
    MixedSources,
    /// The module uses a node the format has no record for.
    Unrepresentable {
        what: &'static str,
    },
    /// The format cannot number so many entries.
    TooLarge,
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "{error}"),
            Self::ForeignSource { format } => write!(f, "module comes from `{format}`"),
            Self::MixedSources => write!(f, "the modules do not fit into one export"),
            Self::Unrepresentable { what } => write!(f, "the export format has no {what}"),
            Self::TooLarge => write!(f, "too many entries for one export"),
        }
    }
}

impl std::error::Error for EmitError {}

impl From<io::Error> for EmitError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

/// Writes one module in the format it was imported from. Importing the output
/// again gives an equal module, if it was self-contained.
pub fn emit(module: &Module, out: &mut impl Write) -> Result<(), EmitError> {
    let mut emitter = Emitter::new(out, &Limits::default());
    emitter.module(module)
}

/// Writes a single term, so that [`crate::read_term`] can read it.
pub fn emit_term(term: &ClosedTerm, out: &mut impl Write) -> Result<(), EmitError> {
    Emitter::new(out, &Limits::default()).module(term.tables())
}

/// Writes modules one after another as a single export.
///
/// Each module's tables come before its declarations, and keys are sorted as
/// in Lean's own exports. An entry that an earlier module had is not written
/// again: `nanoda` stops at the second copy of anything. The entries are
/// compared in full, so that no two different ones are ever mixed up.
#[derive(Debug)]
pub struct Emitter<W> {
    out: W,
    meta: Option<Meta>,
    hasher: RandomState,
    strings: Strings,
    string_ids: IdTable,
    /// Kind, prefix and string, or the two halves of a number.
    names: Vec<[u32; 4]>,
    name_ids: IdTable,
    level_ids: HashMap<[u32; 3], u32>,
    list_ids: HashMap<Box<[u32]>, u32>,
    /// Terms with the identifiers of this export.
    exprs: Spill,
    expr_ids: IdTable,
}

/// Identifiers in the export for the entries of the module being written.
#[derive(Default)]
struct Ids {
    names: Vec<u32>,
    levels: Vec<u32>,
    exprs: Vec<u32>,
}

impl Ids {
    fn name(&self, id: NameId) -> u32 {
        self.names[id.index()]
    }

    fn expr(&self, id: ExprId) -> u32 {
        self.exprs[id.index()]
    }
}

/// The next identifier of a table. The last one is never used, so that one
/// more than an identifier is always a number.
fn next_id(len: usize) -> Result<u32, EmitError> {
    u32::try_from(len).ok().filter(|&id| id < u32::MAX).ok_or(EmitError::TooLarge)
}

impl<W: Write> Emitter<W> {
    /// Keeps some of the earlier terms in memory, as far as the limits allow,
    /// and the others in a temporary file.
    pub fn new(out: W, limits: &Limits) -> Self {
        Self {
            out,
            meta: None,
            hasher: RandomState::new(),
            strings: Strings::default(),
            string_ids: IdTable::default(),
            names: vec![[0; 4]],
            name_ids: IdTable::default(),
            level_ids: HashMap::new(),
            list_ids: HashMap::new(),
            exprs: Spill::new(cache_size(limits)),
            expr_ids: IdTable::default(),
        }
    }

    /// Approximate memory in use, in bytes. It grows with the number of
    /// different names and terms written so far.
    pub fn memory(&self) -> u64 {
        let tables = [&self.string_ids, &self.name_ids, &self.expr_ids];
        let small = self.names.capacity() * size_of::<[u32; 4]>()
            + self.level_ids.capacity() * 20
            + self.list_ids.capacity() * 80;
        tables.iter().map(|table| table.memory()).sum::<u64>()
            + self.strings.memory()
            + self.exprs.memory()
            + small as u64
    }

    /// Finishes writing and returns the output.
    pub fn finish(mut self) -> Result<W, EmitError> {
        self.out.flush()?;
        Ok(self.out)
    }

    /// Adds a module. The modules it imports from must have been added before.
    pub fn module(&mut self, module: &Module) -> Result<(), EmitError> {
        self.header(module.meta())?;
        let mut ids = Ids::default();
        ids.names.reserve_exact(module.names().len());
        for &name in module.names() {
            let id = self.name(module, &ids, name)?;
            ids.names.push(id);
        }
        for &level in module.levels() {
            let id = self.level(&ids, level)?;
            ids.levels.push(id);
        }
        // Lean's exporter writes all universe parameters as levels, and nanoda
        // cannot read a file that lacks one, even if no term uses it.
        for head in module.decls().iter().flat_map(Decl::heads) {
            for &name in &head.level_params {
                self.level(&ids, Level::Param(name))?;
            }
        }
        ids.exprs.reserve_exact(module.exprs().len());
        for &expr in module.exprs() {
            let id = self.expr(module, &ids, expr)?;
            ids.exprs.push(id);
        }
        module.decls().iter().try_for_each(|decl| emit_decl(decl, &ids, &mut self.out))
    }

    fn header(&mut self, meta: &Meta) -> Result<(), EmitError> {
        if meta.source_format != SOURCE_FORMAT {
            return Err(EmitError::ForeignSource { format: meta.source_format.clone() });
        }
        if let Some(first) = &self.meta {
            // An export has room for one producer. The modules may come from
            // several releases that implement the same revision.
            let fits = first.theory == meta.theory
                && first.theory_revision == meta.theory_revision
                && first.source_version == meta.source_version;
            return if fits { Ok(()) } else { Err(EmitError::MixedSources) };
        }
        self.meta = Some(meta.clone());
        let out = &mut self.out;
        out.write_all(b"{\"meta\":{\"exporter\":{\"name\":\"llvtp4lean\",\"version\":\"")?;
        out.write_all(env!("CARGO_PKG_VERSION").as_bytes())?;
        out.write_all(b"\"},\"format\":{\"version\":")?;
        json_string(out, &meta.source_version)?;
        out.write_all(b"},\"lean\":{\"githash\":")?;
        json_string(out, &meta.producer_commit)?;
        out.write_all(b",\"version\":")?;
        json_string(out, &meta.producer_version)?;
        out.write_all(b"}}}\n")?;
        Ok(())
    }

    fn hash(&self, value: impl Hash) -> u32 {
        self.hasher.hash_one(value) as u32
    }

    fn string(&mut self, string: &str) -> Result<u32, EmitError> {
        let hash = self.hash(string);
        let same = |id| Ok::<_, Infallible>(self.strings.get(id) == string);
        let Ok(found) = self.string_ids.find(hash, same);
        if let Some(id) = found {
            return Ok(id);
        }
        next_id(self.strings.len())?;
        let id = self.strings.push(string);
        self.string_ids.insert(hash, id);
        Ok(id)
    }

    fn name(&mut self, module: &Module, ids: &Ids, name: Name) -> Result<u32, EmitError> {
        let entry = match name {
            Name::Anonymous => return Ok(0),
            Name::Str(prefix, string) => {
                [1, ids.name(prefix), self.string(module.string(string))?, 0]
            }
            Name::Num(prefix, number) => {
                [2, ids.name(prefix), number as u32, (number >> 32) as u32]
            }
        };
        let hash = self.hash(entry);
        let same = |id| Ok::<_, Infallible>(self.names[id as usize] == entry);
        let Ok(found) = self.name_ids.find(hash, same);
        if let Some(id) = found {
            return Ok(id);
        }
        let id = next_id(self.names.len())?;
        self.names.push(entry);
        self.name_ids.insert(hash, id);
        let (out, prefix) = (&mut self.out, entry[1]);
        match name {
            Name::Anonymous => unreachable!("handled above"),
            Name::Str(_, string) => {
                write!(out, "{{\"in\":{id},\"str\":{{\"pre\":{prefix},\"str\":")?;
                json_string(out, module.string(string))?;
                out.write_all(b"}}\n")?;
            }
            Name::Num(_, number) => {
                writeln!(out, "{{\"in\":{id},\"num\":{{\"i\":{number},\"pre\":{prefix}}}}}")?;
            }
        }
        Ok(id)
    }

    fn level(&mut self, ids: &Ids, level: Level) -> Result<u32, EmitError> {
        let at = |id: llvtp_ir::LevelId| ids.levels[id.index()];
        let entry = match level {
            Level::Zero => return Ok(0),
            Level::Succ(of) => [1, at(of), 0],
            Level::Max(left, right) => [2, at(left), at(right)],
            Level::IMax(left, right) => [3, at(left), at(right)],
            Level::Param(name) => [4, ids.name(name), 0],
        };
        if let Some(&id) = self.level_ids.get(&entry) {
            return Ok(id);
        }
        // Zero has identifier 0 but no entry.
        let id = next_id(self.level_ids.len() + 1)?;
        self.level_ids.insert(entry, id);
        let (out, [kind, left, right]) = (&mut self.out, entry);
        match kind {
            1 => writeln!(out, "{{\"il\":{id},\"succ\":{left}}}")?,
            2 => writeln!(out, "{{\"il\":{id},\"max\":[{left},{right}]}}")?,
            3 => writeln!(out, "{{\"il\":{id},\"imax\":[{left},{right}]}}")?,
            _ => writeln!(out, "{{\"il\":{id},\"param\":{left}}}")?,
        }
        Ok(id)
    }

    fn expr(&mut self, module: &Module, ids: &Ids, expr: Expr) -> Result<u32, EmitError> {
        let binder = |kind, name, info, ty, body| {
            [kind, ids.name(name), ids.expr(ty), ids.expr(body), info as u32]
        };
        let entry: Record = match expr {
            Expr::BVar(index) => [0, index, 0, 0, 0],
            Expr::Sort(level) => [1, ids.levels[level.index()], 0, 0, 0],
            Expr::Const(name, levels) => {
                let levels = module.level_list(levels).iter();
                let list: Box<[u32]> = levels.map(|level| ids.levels[level.index()]).collect();
                let next = next_id(self.list_ids.len())?;
                [2, ids.name(name), *self.list_ids.entry(list).or_insert(next), 0, 0]
            }
            Expr::App(function, argument) => [3, ids.expr(function), ids.expr(argument), 0, 0],
            Expr::Lam { name, info, ty, body } => binder(4, name, info, ty, body),
            Expr::Pi { name, info, ty, body } => binder(5, name, info, ty, body),
            Expr::Let { name, nondep, ty, value, body } => {
                let kind = 6 | u32::from(nondep) << 8;
                [kind, ids.name(name), ids.expr(ty), ids.expr(value), ids.expr(body)]
            }
            Expr::NatLit(digits) => [7, self.string(module.string(digits))?, 0, 0, 0],
            Expr::StrLit(string) => [8, self.string(module.string(string))?, 0, 0, 0],
            Expr::Proj { type_name, index, value } => {
                [9, ids.name(type_name), index, ids.expr(value), 0]
            }
            Expr::Ext(_) => return Err(EmitError::Unrepresentable { what: "extension terms" }),
        };
        let hash = self.hash(entry);
        let exprs = &mut self.exprs;
        let found = self.expr_ids.find(hash, |id| exprs.get(id).map(|other| other == entry))?;
        if let Some(id) = found {
            return Ok(id);
        }
        let id = next_id(self.exprs.len() as usize)?;
        self.exprs.push(entry)?;
        self.expr_ids.insert(hash, id);
        emit_expr(module, ids, id, expr, &mut self.out)?;
        Ok(id)
    }
}

fn json_string(out: &mut impl Write, string: &str) -> io::Result<()> {
    serde_json::to_writer(out, string).map_err(io::Error::from)
}

fn emit_expr(
    module: &Module,
    ids: &Ids,
    id: u32,
    expr: Expr,
    out: &mut impl Write,
) -> Result<(), EmitError> {
    match expr {
        Expr::BVar(index) => writeln!(out, "{{\"bvar\":{index},\"ie\":{id}}}")?,
        Expr::Sort(level) => {
            writeln!(out, "{{\"ie\":{id},\"sort\":{}}}", ids.levels[level.index()])?
        }
        Expr::Const(name, levels) => {
            write!(out, "{{\"const\":{{\"name\":{},\"us\":", ids.name(name))?;
            list(out, module.level_list(levels), |out, level| {
                write!(out, "{}", ids.levels[level.index()])
            })?;
            writeln!(out, "}},\"ie\":{id}}}")?;
        }
        Expr::App(function, argument) => {
            let (function, argument) = (ids.expr(function), ids.expr(argument));
            writeln!(out, "{{\"app\":{{\"arg\":{argument},\"fn\":{function}}},\"ie\":{id}}}")?;
        }
        Expr::Lam { name, info, ty, body } | Expr::Pi { name, info, ty, body } => {
            let info = match info {
                BinderInfo::Default => "default",
                BinderInfo::Implicit => "implicit",
                BinderInfo::StrictImplicit => "strictImplicit",
                BinderInfo::InstImplicit => "instImplicit",
            };
            let (name, ty, body) = (ids.name(name), ids.expr(ty), ids.expr(body));
            let binder = format_args!(
                "{{\"binderInfo\":\"{info}\",\"body\":{body},\"name\":{name},\"type\":{ty}}}"
            );
            if matches!(expr, Expr::Lam { .. }) {
                writeln!(out, "{{\"ie\":{id},\"lam\":{binder}}}")?;
            } else {
                writeln!(out, "{{\"forallE\":{binder},\"ie\":{id}}}")?;
            }
        }
        Expr::Let { name, nondep, ty, value, body } => writeln!(
            out,
            "{{\"ie\":{id},\"letE\":{{\"body\":{},\"name\":{},\"nondep\":{nondep},\"type\":{},\
             \"value\":{}}}}}",
            ids.expr(body),
            ids.name(name),
            ids.expr(ty),
            ids.expr(value),
        )?,
        Expr::NatLit(digits) => {
            writeln!(out, "{{\"ie\":{id},\"natVal\":\"{}\"}}", module.string(digits))?;
        }
        Expr::StrLit(string) => {
            write!(out, "{{\"ie\":{id},\"strVal\":")?;
            json_string(out, module.string(string))?;
            out.write_all(b"}\n")?;
        }
        Expr::Proj { type_name, index, value } => writeln!(
            out,
            "{{\"ie\":{id},\"proj\":{{\"idx\":{index},\"struct\":{},\"typeName\":{}}}}}",
            ids.expr(value),
            ids.name(type_name),
        )?,
        Expr::Ext(_) => return Err(EmitError::Unrepresentable { what: "extension terms" }),
    }
    Ok(())
}

fn list<W: Write, T>(
    out: &mut W,
    items: &[T],
    mut item: impl FnMut(&mut W, &T) -> io::Result<()>,
) -> io::Result<()> {
    out.write_all(b"[")?;
    for (at, value) in items.iter().enumerate() {
        if at > 0 {
            out.write_all(b",")?;
        }
        item(out, value)?;
    }
    out.write_all(b"]")
}

fn names(out: &mut impl Write, ids: &Ids, key: &str, names: &[NameId]) -> io::Result<()> {
    write!(out, "\"{key}\":")?;
    list(out, names, |out, name| write!(out, "{}", ids.name(*name)))?;
    out.write_all(b",")
}

/// Writes `"levelParams":…,"name":…,`.
fn head(out: &mut impl Write, ids: &Ids, head: &Head) -> io::Result<()> {
    names(out, ids, "levelParams", &head.level_params)?;
    write!(out, "\"name\":{},", ids.name(head.name))
}

fn emit_decl(decl: &Decl, ids: &Ids, out: &mut impl Write) -> Result<(), EmitError> {
    match decl {
        Decl::Axiom { head: h, is_unsafe } => {
            write!(out, "{{\"axiom\":{{\"isUnsafe\":{is_unsafe},")?;
            head(out, ids, h)?;
            writeln!(out, "\"type\":{}}}}}", ids.expr(h.ty))?;
        }
        Decl::Definition { head: h, value, hints, safety, all } => {
            out.write_all(b"{\"def\":{")?;
            names(out, ids, "all", all)?;
            match hints {
                Hints::Opaque => out.write_all(b"\"hints\":\"opaque\",")?,
                Hints::Abbrev => out.write_all(b"\"hints\":\"abbrev\",")?,
                Hints::Regular(height) => write!(out, "\"hints\":{{\"regular\":{height}}},")?,
            }
            head(out, ids, h)?;
            let safety = match safety {
                Safety::Safe => "safe",
                Safety::Unsafe => "unsafe",
                Safety::Partial => "partial",
            };
            let (ty, value) = (ids.expr(h.ty), ids.expr(*value));
            writeln!(out, "\"safety\":\"{safety}\",\"type\":{ty},\"value\":{value}}}}}")?;
        }
        Decl::Theorem { head: h, value, all } => {
            out.write_all(b"{\"thm\":{")?;
            names(out, ids, "all", all)?;
            head(out, ids, h)?;
            writeln!(out, "\"type\":{},\"value\":{}}}}}", ids.expr(h.ty), ids.expr(*value))?;
        }
        Decl::Opaque { head: h, value, is_unsafe, all } => {
            out.write_all(b"{\"opaque\":{")?;
            names(out, ids, "all", all)?;
            write!(out, "\"isUnsafe\":{is_unsafe},")?;
            head(out, ids, h)?;
            writeln!(out, "\"type\":{},\"value\":{}}}}}", ids.expr(h.ty), ids.expr(*value))?;
        }
        Decl::Quot { head: h, kind } => {
            let kind = match kind {
                QuotKind::Type => "type",
                QuotKind::Ctor => "ctor",
                QuotKind::Lift => "lift",
                QuotKind::Ind => "ind",
            };
            write!(out, "{{\"quot\":{{\"kind\":\"{kind}\",")?;
            head(out, ids, h)?;
            writeln!(out, "\"type\":{}}}}}", ids.expr(h.ty))?;
        }
        Decl::Inductive(block) => emit_inductive(block, ids, out)?,
        Decl::Ext(_) => return Err(EmitError::Unrepresentable { what: "extension declarations" }),
    }
    Ok(())
}

fn emit_inductive(block: &InductiveBlock, ids: &Ids, out: &mut impl Write) -> io::Result<()> {
    out.write_all(b"{\"inductive\":{\"ctors\":")?;
    list(out, &block.ctors, |out, ctor| {
        let (index, inductive) = (ctor.index, ids.name(ctor.inductive));
        write!(out, "{{\"cidx\":{index},\"induct\":{inductive},\"isUnsafe\":{},", ctor.is_unsafe)?;
        head(out, ids, &ctor.head)?;
        let (fields, params, ty) = (ctor.num_fields, ctor.num_params, ids.expr(ctor.head.ty));
        write!(out, "\"numFields\":{fields},\"numParams\":{params},\"type\":{ty}}}")
    })?;
    out.write_all(b",\"recs\":")?;
    list(out, &block.recursors, |out, rec| {
        out.write_all(b"{")?;
        names(out, ids, "all", &rec.all)?;
        write!(out, "\"isUnsafe\":{},\"k\":{},", rec.is_unsafe, rec.k)?;
        head(out, ids, &rec.head)?;
        write!(
            out,
            "\"numIndices\":{},\"numMinors\":{},\"numMotives\":{},\"numParams\":{},\"rules\":",
            rec.num_indices, rec.num_minors, rec.num_motives, rec.num_params,
        )?;
        list(out, &rec.rules, |out, rule| {
            let (ctor, fields, rhs) = (ids.name(rule.ctor), rule.num_fields, ids.expr(rule.rhs));
            write!(out, "{{\"ctor\":{ctor},\"nfields\":{fields},\"rhs\":{rhs}}}")
        })?;
        write!(out, ",\"type\":{}}}", ids.expr(rec.head.ty))
    })?;
    out.write_all(b",\"types\":")?;
    list(out, &block.types, |out, ty| {
        out.write_all(b"{")?;
        names(out, ids, "all", &ty.all)?;
        names(out, ids, "ctors", &ty.ctors)?;
        let (rec, reflexive, is_unsafe) = (ty.is_rec, ty.is_reflexive, ty.is_unsafe);
        write!(out, "\"isRec\":{rec},\"isReflexive\":{reflexive},\"isUnsafe\":{is_unsafe},")?;
        head(out, ids, &ty.head)?;
        write!(
            out,
            "\"numIndices\":{},\"numNested\":{},\"numParams\":{},\"type\":{}}}",
            ty.num_indices,
            ty.num_nested,
            ty.num_params,
            ids.expr(ty.head.ty),
        )
    })?;
    out.write_all(b"}}\n")
}
