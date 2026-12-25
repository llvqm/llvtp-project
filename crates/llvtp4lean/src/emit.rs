use std::fmt;
use std::io::{self, Write};

use llvtp_ir::{
    BinderInfo, Decl, Expr, Head, Hints, InductiveBlock, Level, Module, Name, NameId, QuotKind,
    Safety,
};

use crate::SOURCE_FORMAT;

#[derive(Debug)]
#[non_exhaustive]
pub enum EmitError {
    Io(io::Error),
    /// The module was not imported from this format.
    ForeignSource {
        format: String,
    },
    /// The module uses a node the format has no record for.
    Unrepresentable {
        what: &'static str,
    },
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "{error}"),
            Self::ForeignSource { format } => write!(f, "module comes from `{format}`"),
            Self::Unrepresentable { what } => write!(f, "the export format has no {what}"),
        }
    }
}

impl std::error::Error for EmitError {}

impl From<io::Error> for EmitError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

/// Writes a module in the format it was imported from. Importing the output
/// again gives an equal module.
///
/// Tables come first and declarations last, and keys are sorted as in Lean's
/// own exports.
pub fn emit(module: &Module, out: &mut impl Write) -> Result<(), EmitError> {
    let meta = module.meta();
    if meta.source_format != SOURCE_FORMAT {
        return Err(EmitError::ForeignSource { format: meta.source_format.clone() });
    }
    out.write_all(b"{\"meta\":{\"exporter\":{\"name\":\"llvtp4lean\",\"version\":\"")?;
    out.write_all(env!("CARGO_PKG_VERSION").as_bytes())?;
    out.write_all(b"\"},\"format\":{\"version\":")?;
    json_string(out, &meta.source_version)?;
    out.write_all(b"},\"lean\":{\"githash\":")?;
    json_string(out, &meta.producer_commit)?;
    out.write_all(b",\"version\":")?;
    json_string(out, &meta.producer_version)?;
    out.write_all(b"}}}\n")?;

    for (id, name) in module.names().iter().enumerate().skip(1) {
        match *name {
            Name::Anonymous => unreachable!("only entry 0 is anonymous"),
            Name::Str(prefix, string) => {
                write!(out, "{{\"in\":{id},\"str\":{{\"pre\":{},\"str\":", prefix.raw())?;
                json_string(out, module.string(string))?;
                out.write_all(b"}}\n")?;
            }
            Name::Num(prefix, number) => {
                let prefix = prefix.raw();
                writeln!(out, "{{\"in\":{id},\"num\":{{\"i\":{number},\"pre\":{prefix}}}}}")?;
            }
        }
    }
    for (id, level) in module.levels().iter().enumerate().skip(1) {
        match *level {
            Level::Zero => unreachable!("only entry 0 is zero"),
            Level::Succ(of) => writeln!(out, "{{\"il\":{id},\"succ\":{}}}", of.raw())?,
            Level::Max(left, right) => {
                writeln!(out, "{{\"il\":{id},\"max\":[{},{}]}}", left.raw(), right.raw())?;
            }
            Level::IMax(left, right) => {
                writeln!(out, "{{\"il\":{id},\"imax\":[{},{}]}}", left.raw(), right.raw())?;
            }
            Level::Param(name) => writeln!(out, "{{\"il\":{id},\"param\":{}}}", name.raw())?,
        }
    }
    for (id, expr) in module.exprs().iter().enumerate() {
        emit_expr(module, id, *expr, out)?;
    }
    module.decls().iter().try_for_each(|decl| emit_decl(decl, out))
}

fn json_string(out: &mut impl Write, string: &str) -> io::Result<()> {
    serde_json::to_writer(out, string).map_err(io::Error::from)
}

fn emit_expr(
    module: &Module,
    id: usize,
    expr: Expr,
    out: &mut impl Write,
) -> Result<(), EmitError> {
    match expr {
        Expr::BVar(index) => writeln!(out, "{{\"bvar\":{index},\"ie\":{id}}}")?,
        Expr::Sort(level) => writeln!(out, "{{\"ie\":{id},\"sort\":{}}}", level.raw())?,
        Expr::Const(name, levels) => {
            write!(out, "{{\"const\":{{\"name\":{},\"us\":", name.raw())?;
            list(out, module.level_list(levels), |out, level| write!(out, "{}", level.raw()))?;
            writeln!(out, "}},\"ie\":{id}}}")?;
        }
        Expr::App(function, argument) => {
            let (function, argument) = (function.raw(), argument.raw());
            writeln!(out, "{{\"app\":{{\"arg\":{argument},\"fn\":{function}}},\"ie\":{id}}}")?;
        }
        Expr::Lam { name, info, ty, body } | Expr::Pi { name, info, ty, body } => {
            let info = match info {
                BinderInfo::Default => "default",
                BinderInfo::Implicit => "implicit",
                BinderInfo::StrictImplicit => "strictImplicit",
                BinderInfo::InstImplicit => "instImplicit",
            };
            let (name, ty, body) = (name.raw(), ty.raw(), body.raw());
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
            body.raw(),
            name.raw(),
            ty.raw(),
            value.raw(),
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
            value.raw(),
            type_name.raw(),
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

fn names(out: &mut impl Write, key: &str, names: &[NameId]) -> io::Result<()> {
    write!(out, "\"{key}\":")?;
    list(out, names, |out, name| write!(out, "{}", name.raw()))?;
    out.write_all(b",")
}

/// Writes `"levelParams":…,"name":…,`.
fn head(out: &mut impl Write, head: &Head) -> io::Result<()> {
    names(out, "levelParams", &head.level_params)?;
    write!(out, "\"name\":{},", head.name.raw())
}

fn emit_decl(decl: &Decl, out: &mut impl Write) -> Result<(), EmitError> {
    match decl {
        Decl::Axiom { head: h, is_unsafe } => {
            write!(out, "{{\"axiom\":{{\"isUnsafe\":{is_unsafe},")?;
            head(out, h)?;
            writeln!(out, "\"type\":{}}}}}", h.ty.raw())?;
        }
        Decl::Definition { head: h, value, hints, safety, all } => {
            out.write_all(b"{\"def\":{")?;
            names(out, "all", all)?;
            match hints {
                Hints::Opaque => out.write_all(b"\"hints\":\"opaque\",")?,
                Hints::Abbrev => out.write_all(b"\"hints\":\"abbrev\",")?,
                Hints::Regular(height) => write!(out, "\"hints\":{{\"regular\":{height}}},")?,
            }
            head(out, h)?;
            let safety = match safety {
                Safety::Safe => "safe",
                Safety::Unsafe => "unsafe",
                Safety::Partial => "partial",
            };
            let (ty, value) = (h.ty.raw(), value.raw());
            writeln!(out, "\"safety\":\"{safety}\",\"type\":{ty},\"value\":{value}}}}}")?;
        }
        Decl::Theorem { head: h, value, all } => {
            out.write_all(b"{\"thm\":{")?;
            names(out, "all", all)?;
            head(out, h)?;
            writeln!(out, "\"type\":{},\"value\":{}}}}}", h.ty.raw(), value.raw())?;
        }
        Decl::Opaque { head: h, value, is_unsafe, all } => {
            out.write_all(b"{\"opaque\":{")?;
            names(out, "all", all)?;
            write!(out, "\"isUnsafe\":{is_unsafe},")?;
            head(out, h)?;
            writeln!(out, "\"type\":{},\"value\":{}}}}}", h.ty.raw(), value.raw())?;
        }
        Decl::Quot { head: h, kind } => {
            let kind = match kind {
                QuotKind::Type => "type",
                QuotKind::Ctor => "ctor",
                QuotKind::Lift => "lift",
                QuotKind::Ind => "ind",
            };
            write!(out, "{{\"quot\":{{\"kind\":\"{kind}\",")?;
            head(out, h)?;
            writeln!(out, "\"type\":{}}}}}", h.ty.raw())?;
        }
        Decl::Inductive(block) => emit_inductive(block, out)?,
        Decl::Ext(_) => return Err(EmitError::Unrepresentable { what: "extension declarations" }),
    }
    Ok(())
}

fn emit_inductive(block: &InductiveBlock, out: &mut impl Write) -> io::Result<()> {
    out.write_all(b"{\"inductive\":{\"ctors\":")?;
    list(out, &block.ctors, |out, ctor| {
        let (index, inductive) = (ctor.index, ctor.inductive.raw());
        write!(out, "{{\"cidx\":{index},\"induct\":{inductive},\"isUnsafe\":{},", ctor.is_unsafe)?;
        head(out, &ctor.head)?;
        let (fields, params, ty) = (ctor.num_fields, ctor.num_params, ctor.head.ty.raw());
        write!(out, "\"numFields\":{fields},\"numParams\":{params},\"type\":{ty}}}")
    })?;
    out.write_all(b",\"recs\":")?;
    list(out, &block.recursors, |out, rec| {
        out.write_all(b"{")?;
        names(out, "all", &rec.all)?;
        write!(out, "\"isUnsafe\":{},\"k\":{},", rec.is_unsafe, rec.k)?;
        head(out, &rec.head)?;
        write!(
            out,
            "\"numIndices\":{},\"numMinors\":{},\"numMotives\":{},\"numParams\":{},\"rules\":",
            rec.num_indices, rec.num_minors, rec.num_motives, rec.num_params,
        )?;
        list(out, &rec.rules, |out, rule| {
            let (ctor, fields, rhs) = (rule.ctor.raw(), rule.num_fields, rule.rhs.raw());
            write!(out, "{{\"ctor\":{ctor},\"nfields\":{fields},\"rhs\":{rhs}}}")
        })?;
        write!(out, ",\"type\":{}}}", rec.head.ty.raw())
    })?;
    out.write_all(b",\"types\":")?;
    list(out, &block.types, |out, ty| {
        out.write_all(b"{")?;
        names(out, "all", &ty.all)?;
        names(out, "ctors", &ty.ctors)?;
        let (rec, reflexive, is_unsafe) = (ty.is_rec, ty.is_reflexive, ty.is_unsafe);
        write!(out, "\"isRec\":{rec},\"isReflexive\":{reflexive},\"isUnsafe\":{is_unsafe},")?;
        head(out, &ty.head)?;
        write!(
            out,
            "\"numIndices\":{},\"numNested\":{},\"numParams\":{},\"type\":{}}}",
            ty.num_indices,
            ty.num_nested,
            ty.num_params,
            ty.head.ty.raw(),
        )
    })?;
    out.write_all(b"}}\n")
}
