use crate::decode::container_len;
use crate::digest::sha256;
use crate::layout::{self, Sink, len32};
use crate::library::Library;
use crate::limits::within;
use crate::module::{Meta, Module};
use crate::term::{ExprId, LevelId, NameId, StrId};
use crate::{ABI_VERSION, IR_VERSION, IrError, Limits};

/// The byte after the name catches transfers that change line endings, and the
/// last one stops accidental printing of the binary data.
pub(crate) const MAGIC: [u8; 8] = *b"LLVTP\r\n\x1a";
pub(crate) const DIGEST_SHA256: u16 = 1;
pub(crate) const HEADER_LEN: usize = 64;
pub(crate) const ENTRY_LEN: usize = 64;
pub(crate) const ALIGN: usize = 8;

/// Set on sections that a reader may ignore.
pub(crate) const OPTIONAL: u32 = 0x8000_0000;

/// Required sections, in file order.
pub(crate) mod section {
    pub const META: u32 = 1;
    pub const STRINGS: u32 = 2;
    pub const NAMES: u32 = 3;
    pub const LEVELS: u32 = 4;
    pub const EXPRS: u32 = 5;
    pub const DECLS: u32 = 6;
    pub const INDEX: u32 = 7;
    pub const IMPORTS: u32 = 8;
    pub const REQUIRED: [u32; 8] = [META, STRINGS, NAMES, LEVELS, EXPRS, DECLS, INDEX, IMPORTS];
}

/// Extra data stored next to a module. Not covered by the module's digests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptionalSection {
    /// Section number without the optional bit.
    pub kind: u32,
    pub bytes: Vec<u8>,
}

impl OptionalSection {
    /// Check certificates, as text.
    pub const CERTIFICATES: u32 = 1;
}

#[derive(Default)]
struct Bytes(Vec<u8>);

impl Sink for Bytes {
    const SEMANTIC: bool = false;

    fn u8(&mut self, value: u8) {
        self.0.push(value);
    }
    fn u32(&mut self, value: u32) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }
    fn u64(&mut self, value: u64) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }
    fn bytes(&mut self, value: &[u8]) {
        self.0.extend_from_slice(value);
    }
    fn string(&mut self, id: StrId) {
        self.u32(id.0);
    }
    fn name(&mut self, id: NameId) {
        self.u32(id.0);
    }
    fn level(&mut self, id: LevelId) {
        self.u32(id.0);
    }
    fn expr(&mut self, id: ExprId) {
        self.u32(id.0);
    }
}

impl Bytes {
    fn text(&mut self, text: &str) {
        self.u32(len32(text.len()));
        self.bytes(text.as_bytes());
    }
}

fn meta(out: &mut Bytes, meta: &Meta) {
    out.text(&meta.theory);
    out.u32(meta.theory_revision);
    out.text(&meta.producer_name);
    out.text(&meta.producer_version);
    out.text(&meta.producer_commit);
    out.text(&meta.source_format);
    out.text(&meta.source_version);
}

/// Writes a module as a container. Equal modules give equal bytes.
pub fn encode(module: &Module) -> Vec<u8> {
    encode_with(module, &[])
}

/// Like [`encode`], but fails if a reader with these limits would refuse the
/// container because of its size. The library is the reader's after it has linked
/// the module.
pub fn encode_within(
    module: &Module,
    library: &Library,
    limits: &Limits,
) -> Result<Vec<u8>, IrError> {
    for import in module.imports() {
        import.check_length(limits)?;
    }
    let bytes = encode(module);
    let len = container_len(&bytes, limits)?;
    within("memory", module.memory_with(len), limits.memory)?;
    within("memory", library.memory() + module.memory(), limits.memory)?;
    Ok(bytes)
}

/// Like [`encode`], followed by optional sections in the order given.
pub fn encode_with(module: &Module, optional: &[OptionalSection]) -> Vec<u8> {
    let tables = &module.tables;
    let mut sections: Vec<(u32, usize, Vec<u8>)> = Vec::new();
    let mut add = |kind: u32, count: usize, write: &dyn Fn(&mut Bytes)| {
        let mut out = Bytes::default();
        write(&mut out);
        sections.push((kind, count, out.0));
    };
    add(section::META, 1, &|out| meta(out, &module.meta));
    add(section::STRINGS, tables.strings.len(), &|out| {
        tables.strings.iter().for_each(|string| out.text(string));
    });
    // The anonymous name and level zero are implicit entries 0.
    add(section::NAMES, tables.names.len() - 1, &|out| {
        tables.names[1..].iter().for_each(|&name| layout::name(out, name));
    });
    add(section::LEVELS, tables.levels.len() - 1, &|out| {
        tables.levels[1..].iter().for_each(|&level| layout::level(out, level));
    });
    add(section::EXPRS, tables.exprs.len(), &|out| {
        tables.exprs.iter().for_each(|&expr| layout::expr(out, tables, expr));
    });
    add(section::DECLS, module.decls.len(), &|out| {
        module.decls.iter().for_each(|decl| layout::decl(out, decl));
    });
    add(section::INDEX, module.constants.len(), &|out| {
        for (name, decl) in index_entries(module) {
            out.u32(name);
            out.u32(decl);
        }
    });
    add(section::IMPORTS, module.imports.len(), &|out| {
        module.imports.iter().for_each(|import| layout::import(out, import));
    });
    for extra in optional {
        add(OPTIONAL | extra.kind, 1, &|out| out.bytes(&extra.bytes));
    }
    assemble(&sections)
}

/// Constants with the declarations that introduce them, sorted by name index.
pub(crate) fn index_entries(module: &Module) -> Vec<(u32, u32)> {
    let mut entries: Vec<(u32, u32)> =
        module.constants.iter().map(|(name, decl)| (name.0, decl.0)).collect();
    entries.sort_unstable();
    entries
}

pub(crate) fn assemble(sections: &[(u32, usize, Vec<u8>)]) -> Vec<u8> {
    let table_end = HEADER_LEN + sections.len() * ENTRY_LEN;
    let mut table = Bytes::default();
    let mut offset = table_end;
    for (kind, count, bytes) in sections {
        table.u32(*kind);
        table.u32(0);
        table.u64(offset as u64);
        table.u64(bytes.len() as u64);
        table.u64(*count as u64);
        table.bytes(&sha256(bytes).0);
        offset = (offset + bytes.len()).next_multiple_of(ALIGN);
    }

    let mut out = Bytes(Vec::with_capacity(offset));
    out.bytes(&MAGIC);
    for part in [ABI_VERSION.0, ABI_VERSION.1, IR_VERSION.0, IR_VERSION.1, DIGEST_SHA256, 0] {
        out.bytes(&part.to_le_bytes());
    }
    out.u32(len32(sections.len()));
    out.u64(offset as u64);
    let digest = sha256(&[&out.0[..], &table.0[..]].concat());
    out.bytes(&digest.0);
    debug_assert_eq!(out.0.len(), HEADER_LEN);
    out.bytes(&table.0);
    for (.., bytes) in sections {
        out.bytes(bytes);
        out.0.resize(out.0.len().next_multiple_of(ALIGN), 0);
    }
    out.0
}
