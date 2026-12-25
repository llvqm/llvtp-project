use crate::builder::ModuleBuilder;
use crate::decl::{
    Constructor, Decl, ExtDecl, Head, Hints, InductiveBlock, InductiveType, QuotKind, Recursor,
    RecursorRule, Safety,
};
use crate::digest::{Digest, sha256};
use crate::encode::{
    ALIGN, DIGEST_SHA256, ENTRY_LEN, HEADER_LEN, MAGIC, OPTIONAL, OptionalSection, index_entries,
    section,
};
use crate::error::IrError;
use crate::layout::tag;
use crate::limits::{Limits, module_memory, within};
use crate::module::{DeclKey, Meta, Module};
use crate::term::{
    BinderInfo, Expr, ExprId, ExtChild, ExtNode, Level, LevelId, Name, NameId, StrId,
};
use crate::{ABI_VERSION, IR_VERSION};

/// A decoded container.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Container {
    pub module: Module,
    /// Optional sections, known or not, in file order.
    pub optional: Vec<OptionalSection>,
}

/// Reads bounds-checked little-endian fields.
struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
    /// Position of `bytes` in the file, for error messages.
    base: usize,
    what: &'static str,
}

impl<'a> Cursor<'a> {
    fn malformed(&self) -> IrError {
        IrError::Malformed { what: self.what, offset: (self.base + self.at) as u64 }
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], IrError> {
        let end = self.at.checked_add(len).filter(|&end| end <= self.bytes.len());
        let end = end.ok_or_else(|| self.malformed())?;
        let taken = &self.bytes[self.at..end];
        self.at = end;
        Ok(taken)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], IrError> {
        Ok(self.take(N)?.try_into().expect("took exactly N bytes"))
    }

    fn u8(&mut self) -> Result<u8, IrError> {
        Ok(self.array::<1>()?[0])
    }

    fn u16(&mut self) -> Result<u16, IrError> {
        self.array().map(u16::from_le_bytes)
    }

    fn u32(&mut self) -> Result<u32, IrError> {
        self.array().map(u32::from_le_bytes)
    }

    fn u64(&mut self) -> Result<u64, IrError> {
        self.array().map(u64::from_le_bytes)
    }

    fn bool(&mut self) -> Result<bool, IrError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(self.malformed()),
        }
    }

    fn blob(&mut self) -> Result<&'a [u8], IrError> {
        let len = self.u32()?;
        self.take(len as usize)
    }

    fn text(&mut self) -> Result<&'a str, IrError> {
        let bytes = self.blob()?;
        std::str::from_utf8(bytes).map_err(|_| self.malformed())
    }

    fn digest(&mut self) -> Result<Digest, IrError> {
        self.array().map(Digest)
    }

    fn name(&mut self) -> Result<NameId, IrError> {
        self.u32().map(NameId)
    }

    fn level(&mut self) -> Result<LevelId, IrError> {
        self.u32().map(LevelId)
    }

    fn expr(&mut self) -> Result<ExprId, IrError> {
        self.u32().map(ExprId)
    }

    /// Reads a counted list. Nothing is reserved up front, so a false count
    /// costs no more than the bytes that are really there.
    fn list<T>(
        &mut self,
        limits: &Limits,
        mut item: impl FnMut(&mut Self) -> Result<T, IrError>,
    ) -> Result<Box<[T]>, IrError> {
        let count = self.u32()?;
        within("list length", count.into(), limits.list_len.into())?;
        (0..count).map(|_| item(self)).collect()
    }

    fn finish(self) -> Result<(), IrError> {
        if self.at == self.bytes.len() { Ok(()) } else { Err(self.malformed()) }
    }
}

struct Section<'a> {
    kind: u32,
    count: u64,
    offset: usize,
    bytes: &'a [u8],
}

impl<'a> Section<'a> {
    fn cursor(&self, what: &'static str) -> Cursor<'a> {
        Cursor { bytes: self.bytes, at: 0, base: self.offset, what }
    }
}

/// Reads and fully validates a container.
///
/// Success means that every digest matched, every reference points backwards,
/// every declaration is closed and refers to earlier ones, and re-encoding
/// gives the same bytes. It says nothing about whether proofs are correct.
pub fn decode(bytes: &[u8], limits: &Limits) -> Result<Container, IrError> {
    within("container bytes", bytes.len() as u64, limits.container_bytes)?;
    let sections = read_sections(bytes)?;
    let (required, optional) = sections.split_at(section::REQUIRED.len());
    let [meta, strings, names, levels, exprs, decls, index, imports] = required else {
        unreachable!("read_sections returns all required sections");
    };

    let symbols = strings.count.saturating_add(names.count).saturating_add(levels.count);
    let constants = index.count.saturating_add(imports.count);
    let memory = module_memory(exprs.count, symbols, constants, bytes.len() as u64);

    let mut builder = ModuleBuilder::new(limits.clone());
    let duplicate = |what| IrError::NotCanonical { what };

    let mut cursor = strings.cursor("string table");
    within("strings", strings.count, limits.symbols.into())?;
    within("names", names.count, limits.symbols.into())?;
    within("levels", levels.count, limits.symbols.into())?;
    within("terms", exprs.count, limits.exprs.into())?;
    within("declarations", decls.count, limits.decls.into())?;
    within("imports", imports.count, limits.decls.into())?;
    within("memory", memory, limits.memory)?;
    for at in 0..strings.count {
        if u64::from(builder.string(cursor.text()?)?.0) != at {
            return Err(duplicate("duplicate string"));
        }
    }
    cursor.finish()?;

    let mut cursor = names.cursor("name table");
    for at in 1..=names.count {
        let name = read_name(&mut cursor)?;
        if u64::from(builder.name(name)?.0) != at {
            return Err(duplicate("duplicate name"));
        }
    }
    cursor.finish()?;

    let mut cursor = levels.cursor("level table");
    for at in 1..=levels.count {
        let level = read_level(&mut cursor)?;
        if u64::from(builder.level(level)?.0) != at {
            return Err(duplicate("duplicate level"));
        }
    }
    cursor.finish()?;

    let mut cursor = exprs.cursor("term table");
    for at in 0..exprs.count {
        if u64::from(read_expr(&mut cursor, &mut builder)?.0) != at {
            return Err(duplicate("duplicate term"));
        }
    }
    cursor.finish()?;

    let mut cursor = imports.cursor("import table");
    for _ in 0..imports.count {
        let key = DeclKey {
            name: cursor.digest()?,
            closure: cursor.digest()?,
            semantic_closure: cursor.digest()?,
        };
        for constant in cursor.list(limits, Cursor::name)? {
            builder.import(constant, &key)?;
        }
    }
    cursor.finish()?;

    let mut cursor = decls.cursor("declaration table");
    for _ in 0..decls.count {
        let decl = read_decl(&mut cursor, limits)?;
        builder.add_decl(decl)?;
    }
    cursor.finish()?;

    let (module, canonical) = builder.finish_canonical(read_meta(meta)?);
    if !canonical || module.imports.len() as u64 != imports.count {
        return Err(IrError::NotCanonical { what: "table order" });
    }
    check_index(index, &module)?;

    let optional = (optional.iter())
        .map(|section| OptionalSection {
            kind: section.kind & !OPTIONAL,
            bytes: section.bytes.to_vec(),
        })
        .collect();
    Ok(Container { module, optional })
}

/// Checks the versions in a header and returns the number of sections and the
/// length of the container.
fn read_header(header: &mut Cursor<'_>) -> Result<(u32, u64), IrError> {
    if !header.bytes.starts_with(&MAGIC) {
        return Err(IrError::NotAContainer);
    }
    header.take(MAGIC.len())?;
    let abi = (header.u16()?, header.u16()?);
    let ir = (header.u16()?, header.u16()?);
    let digest = header.u16()?;
    let reserved = header.u16()?;
    // A draft ABI has no compatible neighbours.
    let abi_ok = abi.0 == ABI_VERSION.0 && (ABI_VERSION.0 != 0 || abi.1 == ABI_VERSION.1);
    if !abi_ok {
        let found = format!("{}.{}", abi.0, abi.1);
        return Err(IrError::UnsupportedVersion { what: "ABI version", found });
    }
    if ir.0 != IR_VERSION.0 || ir.1 > IR_VERSION.1 {
        let found = format!("{}.{}", ir.0, ir.1);
        return Err(IrError::UnsupportedVersion { what: "IR version", found });
    }
    if digest != DIGEST_SHA256 {
        let found = digest.to_string();
        return Err(IrError::UnsupportedVersion { what: "digest algorithm", found });
    }
    if reserved != 0 {
        return Err(header.malformed());
    }
    Ok((header.u32()?, header.u64()?))
}

/// The length of the container that starts with these bytes.
pub(crate) fn container_len(start: &[u8], limits: &Limits) -> Result<u64, IrError> {
    let (_, len) = read_header(&mut Cursor { bytes: start, at: 0, base: 0, what: "header" })?;
    within("container bytes", len, limits.container_bytes)?;
    within("memory", len, limits.memory)?;
    Ok(len)
}

/// Checks the header and section table, and that the sections tile the file.
fn read_sections(bytes: &[u8]) -> Result<Vec<Section<'_>>, IrError> {
    let mut header = Cursor { bytes, at: 0, base: 0, what: "header" };
    let (count, file_len) = read_header(&mut header)?;
    let count = count as usize;
    if file_len != bytes.len() as u64 {
        return Err(IrError::Malformed { what: "file length", offset: bytes.len() as u64 });
    }
    let signed = header.at;
    let stored: [u8; 32] = header.array()?;
    debug_assert_eq!(header.at, HEADER_LEN);
    let table_len = count.checked_mul(ENTRY_LEN).ok_or_else(|| header.malformed())?;
    let table = header.take(table_len)?;
    if sha256(&[&bytes[..signed], table].concat()).0 != stored {
        return Err(IrError::DigestMismatch { what: "header" });
    }

    let mut entries = Cursor { bytes: table, at: 0, base: HEADER_LEN, what: "section table" };
    let mut offset = HEADER_LEN + table_len;
    let mut sections: Vec<Section<'_>> = Vec::new();
    for _ in 0..count {
        let kind = entries.u32()?;
        let flags = entries.u32()?;
        let start = entries.u64()?;
        let len = entries.u64()?;
        let item_count = entries.u64()?;
        let digest: [u8; 32] = entries.array()?;
        let expected = section::REQUIRED.get(sections.len());
        if kind & OPTIONAL == 0 && expected != Some(&kind) {
            let known = section::REQUIRED.contains(&kind);
            return Err(if known { entries.malformed() } else { IrError::UnknownSection { kind } });
        }
        if kind & OPTIONAL != 0 && expected.is_some() || flags != 0 || start != offset as u64 {
            return Err(entries.malformed());
        }
        let end = usize::try_from(len).ok().and_then(|len| offset.checked_add(len));
        let end = end.filter(|&end| end <= bytes.len()).ok_or_else(|| entries.malformed())?;
        let padded = end.checked_next_multiple_of(ALIGN).filter(|&end| end <= bytes.len());
        let padded = padded.ok_or_else(|| entries.malformed())?;
        if bytes[end..padded].iter().any(|&byte| byte != 0) {
            return Err(IrError::Malformed { what: "padding", offset: end as u64 });
        }
        let content = &bytes[offset..end];
        if sha256(content).0 != digest {
            return Err(IrError::DigestMismatch { what: "section" });
        }
        sections.push(Section { kind, count: item_count, offset, bytes: content });
        offset = padded;
    }
    if sections.len() < section::REQUIRED.len() || offset != bytes.len() {
        return Err(entries.malformed());
    }
    Ok(sections)
}

fn read_meta(section: &Section<'_>) -> Result<Meta, IrError> {
    let mut cursor = section.cursor("metadata");
    if section.count != 1 {
        return Err(cursor.malformed());
    }
    let meta = Meta {
        theory: cursor.text()?.to_owned(),
        theory_revision: cursor.u32()?,
        producer_name: cursor.text()?.to_owned(),
        producer_version: cursor.text()?.to_owned(),
        producer_commit: cursor.text()?.to_owned(),
        source_format: cursor.text()?.to_owned(),
        source_version: cursor.text()?.to_owned(),
    };
    cursor.finish()?;
    Ok(meta)
}

/// The index is redundant, so it is compared rather than trusted.
fn check_index(section: &Section<'_>, module: &Module) -> Result<(), IrError> {
    let mut cursor = section.cursor("constant index");
    let entries = index_entries(module);
    if section.count != entries.len() as u64 {
        return Err(cursor.malformed());
    }
    for entry in entries {
        if (cursor.u32()?, cursor.u32()?) != entry {
            return Err(cursor.malformed());
        }
    }
    cursor.finish()
}

fn read_name(cursor: &mut Cursor<'_>) -> Result<Name, IrError> {
    Ok(match cursor.u8()? {
        tag::NAME_STR => Name::Str(cursor.name()?, StrId(cursor.u32()?)),
        tag::NAME_NUM => Name::Num(cursor.name()?, cursor.u64()?),
        _ => return Err(cursor.malformed()),
    })
}

fn read_level(cursor: &mut Cursor<'_>) -> Result<Level, IrError> {
    Ok(match cursor.u8()? {
        tag::LEVEL_SUCC => Level::Succ(cursor.level()?),
        tag::LEVEL_MAX => Level::Max(cursor.level()?, cursor.level()?),
        tag::LEVEL_IMAX => Level::IMax(cursor.level()?, cursor.level()?),
        tag::LEVEL_PARAM => Level::Param(cursor.name()?),
        _ => return Err(cursor.malformed()),
    })
}

fn read_expr(cursor: &mut Cursor<'_>, builder: &mut ModuleBuilder) -> Result<ExprId, IrError> {
    let tag = cursor.u8()?;
    let expr = match tag {
        tag::BVAR => Expr::BVar(cursor.u32()?),
        tag::SORT => Expr::Sort(cursor.level()?),
        tag::CONST => {
            let name = cursor.name()?;
            let levels = cursor.list(builder.limits(), Cursor::level)?;
            Expr::Const(name, builder.levels(&levels)?)
        }
        tag::APP => Expr::App(cursor.expr()?, cursor.expr()?),
        tag::LAM | tag::PI => {
            let info = BinderInfo::from_u8(cursor.u8()?).ok_or_else(|| cursor.malformed())?;
            let (name, ty, body) = (cursor.name()?, cursor.expr()?, cursor.expr()?);
            if tag == tag::LAM {
                Expr::Lam { name, info, ty, body }
            } else {
                Expr::Pi { name, info, ty, body }
            }
        }
        tag::LET => Expr::Let {
            nondep: cursor.bool()?,
            name: cursor.name()?,
            ty: cursor.expr()?,
            value: cursor.expr()?,
            body: cursor.expr()?,
        },
        tag::NAT_LIT => Expr::NatLit(StrId(cursor.u32()?)),
        tag::STR_LIT => Expr::StrLit(StrId(cursor.u32()?)),
        tag::PROJ => {
            Expr::Proj { type_name: cursor.name()?, index: cursor.u32()?, value: cursor.expr()? }
        }
        tag::EXT => {
            let tag = cursor.u32()?;
            let children = cursor.list(builder.limits(), |cursor| {
                Ok(ExtChild { binders: cursor.u32()?, expr: cursor.expr()? })
            })?;
            let payload = cursor.blob()?.into();
            return builder.ext(ExtNode { tag, children, payload });
        }
        _ => return Err(cursor.malformed()),
    };
    builder.expr(expr)
}

fn read_head(cursor: &mut Cursor<'_>, limits: &Limits) -> Result<Head, IrError> {
    Ok(Head {
        name: cursor.name()?,
        level_params: cursor.list(limits, Cursor::name)?,
        ty: cursor.expr()?,
    })
}

fn read_decl(cursor: &mut Cursor<'_>, limits: &Limits) -> Result<Decl, IrError> {
    Ok(match cursor.u8()? {
        tag::AXIOM => Decl::Axiom { head: read_head(cursor, limits)?, is_unsafe: cursor.bool()? },
        tag::DEFINITION => Decl::Definition {
            head: read_head(cursor, limits)?,
            value: cursor.expr()?,
            hints: match cursor.u8()? {
                tag::HINT_OPAQUE => Hints::Opaque,
                tag::HINT_ABBREV => Hints::Abbrev,
                tag::HINT_REGULAR => Hints::Regular(cursor.u32()?),
                _ => return Err(cursor.malformed()),
            },
            safety: match cursor.u8()? {
                0 => Safety::Safe,
                1 => Safety::Unsafe,
                2 => Safety::Partial,
                _ => return Err(cursor.malformed()),
            },
            all: cursor.list(limits, Cursor::name)?,
        },
        tag::THEOREM => Decl::Theorem {
            head: read_head(cursor, limits)?,
            value: cursor.expr()?,
            all: cursor.list(limits, Cursor::name)?,
        },
        tag::OPAQUE => Decl::Opaque {
            head: read_head(cursor, limits)?,
            value: cursor.expr()?,
            is_unsafe: cursor.bool()?,
            all: cursor.list(limits, Cursor::name)?,
        },
        tag::QUOT => Decl::Quot {
            head: read_head(cursor, limits)?,
            kind: match cursor.u8()? {
                0 => QuotKind::Type,
                1 => QuotKind::Ctor,
                2 => QuotKind::Lift,
                3 => QuotKind::Ind,
                _ => return Err(cursor.malformed()),
            },
        },
        tag::INDUCTIVE => Decl::Inductive(Box::new(InductiveBlock {
            types: cursor.list(limits, |cursor| read_inductive_type(cursor, limits))?,
            ctors: cursor.list(limits, |cursor| read_constructor(cursor, limits))?,
            recursors: cursor.list(limits, |cursor| read_recursor(cursor, limits))?,
        })),
        tag::EXT => Decl::Ext(Box::new(ExtDecl {
            tag: cursor.u32()?,
            head: read_head(cursor, limits)?,
            exprs: cursor.list(limits, Cursor::expr)?,
            payload: cursor.blob()?.into(),
        })),
        _ => return Err(cursor.malformed()),
    })
}

fn read_inductive_type(cursor: &mut Cursor<'_>, limits: &Limits) -> Result<InductiveType, IrError> {
    Ok(InductiveType {
        head: read_head(cursor, limits)?,
        num_params: cursor.u32()?,
        num_indices: cursor.u32()?,
        num_nested: cursor.u32()?,
        is_rec: cursor.bool()?,
        is_reflexive: cursor.bool()?,
        is_unsafe: cursor.bool()?,
        all: cursor.list(limits, Cursor::name)?,
        ctors: cursor.list(limits, Cursor::name)?,
    })
}

fn read_constructor(cursor: &mut Cursor<'_>, limits: &Limits) -> Result<Constructor, IrError> {
    Ok(Constructor {
        head: read_head(cursor, limits)?,
        inductive: cursor.name()?,
        index: cursor.u32()?,
        num_params: cursor.u32()?,
        num_fields: cursor.u32()?,
        is_unsafe: cursor.bool()?,
    })
}

fn read_recursor(cursor: &mut Cursor<'_>, limits: &Limits) -> Result<Recursor, IrError> {
    Ok(Recursor {
        head: read_head(cursor, limits)?,
        num_params: cursor.u32()?,
        num_indices: cursor.u32()?,
        num_motives: cursor.u32()?,
        num_minors: cursor.u32()?,
        k: cursor.bool()?,
        is_unsafe: cursor.bool()?,
        all: cursor.list(limits, Cursor::name)?,
        rules: cursor.list(limits, |cursor| {
            Ok(RecursorRule {
                ctor: cursor.name()?,
                num_fields: cursor.u32()?,
                rhs: cursor.expr()?,
            })
        })?,
    })
}
