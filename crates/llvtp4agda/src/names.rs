use llvtp_ir::{Module, Name, NameId};
use llvtp_source::{EmitError, Language};

/// Agda allows almost any text as a name. An underscore in it stands for an argument, so
/// it is not covered here. Neither is what is not ASCII.
fn is_plain(text: &str) -> bool {
    // A hyphen is part of a name, but two of them begin a comment, and one before `>` is
    // part of an arrow.
    !text.is_empty()
        && text.split('-').enumerate().all(|(index, part)| {
            let mut bytes = part.bytes();
            let starts = bytes.next().is_some_and(|byte| {
                byte.is_ascii_alphabetic() || index > 0 && byte.is_ascii_digit()
            });
            starts && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'\'')
        })
}

/// What Agda reads as something else than a name, with what a pragma can add.
const KEYWORDS: [&str; 52] = [
    "Prop",
    "SSet",
    "Set",
    "abstract",
    "as",
    "coinductive",
    "constructor",
    "data",
    "do",
    "eta-equality",
    "extended",
    "field",
    "forall",
    "hiding",
    "import",
    "in",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "instance",
    "interleaved",
    "let",
    "macro",
    "module",
    "mutual",
    "no-eta-equality",
    "opaque",
    "open",
    "overlap",
    "pattern",
    "postulate",
    "primitive",
    "private",
    "public",
    "quote",
    "quoteTerm",
    "record",
    "renaming",
    "rewrite",
    "syntax",
    "tactic",
    "to",
    "unfolding",
    "unquote",
    "unquoteDecl",
    "unquoteDef",
    "using",
    "variable",
    "where",
    "with",
    "λ",
];

pub(crate) static AGDA: Language = Language { is_plain, keywords: &KEYWORDS };

/// The library whose definitions are Agda's own.
pub(crate) const STANDARD: &str = "Agda.Builtin.Equality";

/// The only names that are not plain.
const EQUALITY: [&[&str]; 2] =
    [&["Agda", "Builtin", "Equality", "_≡_"], &["Agda", "Builtin", "Equality", "_≡_", "refl"]];

pub(crate) fn is_equality(parts: &[&str]) -> bool {
    EQUALITY.contains(&parts)
}

/// The full name of a constant.
pub(crate) fn path(module: &Module, name: NameId) -> Result<String, EmitError> {
    let mut parts = Vec::new();
    let mut rest = name;
    while let (Name::Str(prefix, part), true) = (module.names()[rest.index()], parts.len() < 6) {
        parts.push(module.string(part));
        rest = prefix;
    }
    parts.reverse();
    if rest == NameId::ANONYMOUS && is_equality(&parts) {
        return Ok(parts.join("."));
    }
    AGDA.path(module, name)
}
