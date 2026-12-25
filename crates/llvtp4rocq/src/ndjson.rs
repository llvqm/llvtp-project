//! The records of the export, exactly as the plugin writes them.

use serde::Deserialize;

/// One line. It has either `end`, `meta` or a declaration, or an identifier and what
/// it stands for.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Line {
    /// Identifiers of names, levels and terms.
    #[serde(rename = "in")]
    pub name_id: Option<u32>,
    #[serde(rename = "il")]
    pub level_id: Option<u32>,
    #[serde(rename = "ie")]
    pub term_id: Option<u32>,

    pub str: Option<StrName>,

    pub succ: Option<u32>,
    pub max: Option<[u32; 2]>,
    pub param: Option<u32>,

    pub bvar: Option<u32>,
    pub sort: Option<u32>,
    #[serde(rename = "const")]
    pub constant: Option<Const>,
    pub app: Option<App>,
    pub lam: Option<Binder>,
    pub pi: Option<Binder>,
    #[serde(rename = "match")]
    pub matching: Option<Match>,
    pub fix: Option<Fix>,

    pub meta: Option<Meta>,
    pub def: Option<Def>,
    pub inductive: Option<Inductive>,
    pub end: Option<End>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StrName {
    pub pre: u32,
    pub str: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Const {
    pub name: u32,
    pub us: Vec<u32>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct App {
    #[serde(rename = "fn")]
    pub function: u32,
    pub arg: u32,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binder {
    pub name: u32,
    #[serde(rename = "type")]
    pub ty: u32,
    pub body: u32,
}

/// A term under some variables without names or types.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Scope {
    pub binders: u32,
    pub body: u32,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Match {
    #[serde(rename = "type")]
    pub ty: u32,
    #[serde(rename = "return")]
    pub result: Scope,
    pub value: u32,
    pub branches: Vec<Scope>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fix {
    #[serde(rename = "type")]
    pub ty: u32,
    pub body: Scope,
    /// The number of the argument that gets smaller, from 0.
    #[serde(rename = "struct")]
    pub argument: u32,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Meta {
    pub format: Format,
    pub rocq: Rocq,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Format {
    pub name: String,
    pub version: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rocq {
    pub version: String,
    /// The number that compiled files begin with.
    pub vo: u32,
}

/// Left side, `<` or `<=`, right side.
pub type Constraint = (u32, String, u32);

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Def {
    pub name: u32,
    pub universes: Vec<u32>,
    pub constraints: Vec<Constraint>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub opaque: bool,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Inductive {
    pub name: u32,
    pub universes: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub params: u32,
    pub indices: u32,
    pub constructors: Vec<Constructor>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Constructor {
    pub name: u32,
    #[serde(rename = "type")]
    pub ty: u32,
    pub fields: u32,
}

/// The last line, by which a file that was cut off is noticed.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct End {
    pub declarations: usize,
}
