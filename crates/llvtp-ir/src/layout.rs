//! The one definition of field order, shared by the container encoder and the
//! content digests. A container writes references as table indices, a digest
//! writes them as the digests of what they refer to. Imports are not part of
//! any digest, because closure digests already cover them.

use crate::decl::{Decl, Head, Hints};
use crate::module::{Import, Tables};
use crate::term::{Expr, ExprId, Level, LevelId, Name, NameId, StrId};

pub(crate) mod tag {
    pub const NAME_STR: u8 = 1;
    pub const NAME_NUM: u8 = 2;

    pub const LEVEL_SUCC: u8 = 1;
    pub const LEVEL_MAX: u8 = 2;
    pub const LEVEL_IMAX: u8 = 3;
    pub const LEVEL_PARAM: u8 = 4;

    pub const BVAR: u8 = 0;
    pub const SORT: u8 = 1;
    pub const CONST: u8 = 2;
    pub const APP: u8 = 3;
    pub const LAM: u8 = 4;
    pub const PI: u8 = 5;
    pub const LET: u8 = 6;
    pub const NAT_LIT: u8 = 7;
    pub const STR_LIT: u8 = 8;
    pub const PROJ: u8 = 9;

    pub const AXIOM: u8 = 1;
    pub const DEFINITION: u8 = 2;
    pub const THEOREM: u8 = 3;
    pub const OPAQUE: u8 = 4;
    pub const QUOT: u8 = 5;
    pub const INDUCTIVE: u8 = 6;

    /// Extension terms and declarations.
    pub const EXT: u8 = 0x7f;

    pub const HINT_OPAQUE: u8 = 0;
    pub const HINT_ABBREV: u8 = 1;
    pub const HINT_REGULAR: u8 = 2;
}

pub(crate) trait Sink {
    /// Leave out what does not affect meaning: binder names and binder info,
    /// unfolding hints and grouping metadata.
    const SEMANTIC: bool;

    fn u8(&mut self, value: u8);
    fn u32(&mut self, value: u32);
    fn u64(&mut self, value: u64);
    fn bytes(&mut self, value: &[u8]);
    fn string(&mut self, id: StrId);
    fn name(&mut self, id: NameId);
    fn level(&mut self, id: LevelId);
    fn expr(&mut self, id: ExprId);
}

/// Table and list lengths are bounded by [`crate::Limits`], far below `u32`.
pub(crate) fn len32(len: usize) -> u32 {
    u32::try_from(len).expect("length was checked against the limits")
}

fn names<S: Sink>(sink: &mut S, names: &[NameId]) {
    sink.u32(len32(names.len()));
    names.iter().for_each(|&name| sink.name(name));
}

fn blob<S: Sink>(sink: &mut S, bytes: &[u8]) {
    sink.u32(len32(bytes.len()));
    sink.bytes(bytes);
}

/// Writes any name except the anonymous one, which is implicit.
pub(crate) fn name<S: Sink>(sink: &mut S, name: Name) {
    match name {
        Name::Anonymous => unreachable!("the anonymous name is never written"),
        Name::Str(prefix, string) => {
            sink.u8(tag::NAME_STR);
            sink.name(prefix);
            sink.string(string);
        }
        Name::Num(prefix, number) => {
            sink.u8(tag::NAME_NUM);
            sink.name(prefix);
            sink.u64(number);
        }
    }
}

/// Writes any level except zero, which is implicit.
pub(crate) fn level<S: Sink>(sink: &mut S, level: Level) {
    match level {
        Level::Zero => unreachable!("level zero is never written"),
        Level::Succ(of) => {
            sink.u8(tag::LEVEL_SUCC);
            sink.level(of);
        }
        Level::Max(left, right) => {
            sink.u8(tag::LEVEL_MAX);
            sink.level(left);
            sink.level(right);
        }
        Level::IMax(left, right) => {
            sink.u8(tag::LEVEL_IMAX);
            sink.level(left);
            sink.level(right);
        }
        Level::Param(name) => {
            sink.u8(tag::LEVEL_PARAM);
            sink.name(name);
        }
    }
}

pub(crate) fn expr<S: Sink>(sink: &mut S, tables: &Tables, expr: Expr) {
    match expr {
        Expr::BVar(index) => {
            sink.u8(tag::BVAR);
            sink.u32(index);
        }
        Expr::Sort(level) => {
            sink.u8(tag::SORT);
            sink.level(level);
        }
        Expr::Const(name, levels) => {
            let levels = &tables.level_lists[levels.index()];
            sink.u8(tag::CONST);
            sink.name(name);
            sink.u32(len32(levels.len()));
            levels.iter().for_each(|&level| sink.level(level));
        }
        Expr::App(function, argument) => {
            sink.u8(tag::APP);
            sink.expr(function);
            sink.expr(argument);
        }
        Expr::Lam { name, info, ty, body } | Expr::Pi { name, info, ty, body } => {
            sink.u8(if matches!(expr, Expr::Lam { .. }) { tag::LAM } else { tag::PI });
            if !S::SEMANTIC {
                sink.u8(info as u8);
                sink.name(name);
            }
            sink.expr(ty);
            sink.expr(body);
        }
        Expr::Let { name, nondep, ty, value, body } => {
            sink.u8(tag::LET);
            if !S::SEMANTIC {
                sink.u8(nondep.into());
                sink.name(name);
            }
            sink.expr(ty);
            sink.expr(value);
            sink.expr(body);
        }
        Expr::NatLit(digits) => {
            sink.u8(tag::NAT_LIT);
            sink.string(digits);
        }
        Expr::StrLit(string) => {
            sink.u8(tag::STR_LIT);
            sink.string(string);
        }
        Expr::Proj { type_name, index, value } => {
            sink.u8(tag::PROJ);
            sink.name(type_name);
            sink.u32(index);
            sink.expr(value);
        }
        Expr::Ext(ext) => {
            let node = &tables.exts[ext.index()];
            sink.u8(tag::EXT);
            sink.u32(node.tag);
            sink.u32(len32(node.children.len()));
            for child in &node.children {
                sink.u32(child.binders);
                sink.expr(child.expr);
            }
            blob(sink, &node.payload);
        }
    }
}

pub(crate) fn import<S: Sink>(sink: &mut S, import: &Import) {
    let key = &import.key;
    for digest in [key.name, key.closure, key.semantic_closure] {
        sink.bytes(&digest.0);
    }
    names(sink, &import.constants);
}

fn head<S: Sink>(sink: &mut S, head: &Head) {
    sink.name(head.name);
    names(sink, &head.level_params);
    sink.expr(head.ty);
}

pub(crate) fn decl<S: Sink>(sink: &mut S, decl: &Decl) {
    let all = |sink: &mut S, all: &[NameId]| {
        if !S::SEMANTIC {
            names(sink, all);
        }
    };
    match decl {
        Decl::Axiom { head: h, is_unsafe } => {
            sink.u8(tag::AXIOM);
            head(sink, h);
            sink.u8((*is_unsafe).into());
        }
        Decl::Definition { head: h, value, hints, safety, all: group } => {
            sink.u8(tag::DEFINITION);
            head(sink, h);
            sink.expr(*value);
            if !S::SEMANTIC {
                match hints {
                    Hints::Opaque => sink.u8(tag::HINT_OPAQUE),
                    Hints::Abbrev => sink.u8(tag::HINT_ABBREV),
                    Hints::Regular(height) => {
                        sink.u8(tag::HINT_REGULAR);
                        sink.u32(*height);
                    }
                }
            }
            sink.u8(*safety as u8);
            all(sink, group);
        }
        Decl::Theorem { head: h, value, all: group } => {
            sink.u8(tag::THEOREM);
            head(sink, h);
            sink.expr(*value);
            all(sink, group);
        }
        Decl::Opaque { head: h, value, is_unsafe, all: group } => {
            sink.u8(tag::OPAQUE);
            head(sink, h);
            sink.expr(*value);
            sink.u8((*is_unsafe).into());
            all(sink, group);
        }
        Decl::Quot { head: h, kind } => {
            sink.u8(tag::QUOT);
            head(sink, h);
            sink.u8(*kind as u8);
        }
        Decl::Inductive(block) => {
            sink.u8(tag::INDUCTIVE);
            sink.u32(len32(block.types.len()));
            for ty in &block.types {
                head(sink, &ty.head);
                sink.u32(ty.num_params);
                sink.u32(ty.num_indices);
                sink.u32(ty.num_nested);
                sink.u8(ty.is_rec.into());
                sink.u8(ty.is_reflexive.into());
                sink.u8(ty.is_unsafe.into());
                all(sink, &ty.all);
                names(sink, &ty.ctors);
            }
            sink.u32(len32(block.ctors.len()));
            for ctor in &block.ctors {
                head(sink, &ctor.head);
                sink.name(ctor.inductive);
                sink.u32(ctor.index);
                sink.u32(ctor.num_params);
                sink.u32(ctor.num_fields);
                sink.u8(ctor.is_unsafe.into());
            }
            sink.u32(len32(block.recursors.len()));
            for rec in &block.recursors {
                head(sink, &rec.head);
                sink.u32(rec.num_params);
                sink.u32(rec.num_indices);
                sink.u32(rec.num_motives);
                sink.u32(rec.num_minors);
                sink.u8(rec.k.into());
                sink.u8(rec.is_unsafe.into());
                all(sink, &rec.all);
                sink.u32(len32(rec.rules.len()));
                for rule in &rec.rules {
                    sink.name(rule.ctor);
                    sink.u32(rule.num_fields);
                    sink.expr(rule.rhs);
                }
            }
        }
        Decl::Ext(ext) => {
            sink.u8(tag::EXT);
            sink.u32(ext.tag);
            head(sink, &ext.head);
            sink.u32(len32(ext.exprs.len()));
            ext.exprs.iter().for_each(|&expr| sink.expr(expr));
            blob(sink, &ext.payload);
        }
    }
}
