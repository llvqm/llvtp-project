//! The records of the export format, exactly as `leanexport` writes them.

use std::borrow::Cow;
use std::fmt;

use serde::Deserialize;
use serde::de::{Deserializer, Error, MapAccess, Visitor};

/// Which table a record adds to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Space {
    Name,
    Level,
    Expr,
}

/// One line: an optional identifier and exactly one payload.
#[derive(Debug)]
pub struct Record<'a> {
    pub id: Option<(Space, u32)>,
    pub payload: Payload<'a>,
}

#[derive(Debug)]
pub enum Payload<'a> {
    Meta(Meta),
    Str(StrName<'a>),
    Num(NumName),
    Succ(u32),
    Max([u32; 2]),
    IMax([u32; 2]),
    Param(u32),
    BVar(u32),
    Sort(u32),
    Const(Const),
    App(App),
    Lam(Binder),
    ForallE(Binder),
    LetE(LetE),
    Proj(Proj),
    NatVal(String),
    StrVal(String),
    Axiom(Axiom),
    Def(Def),
    Thm(Thm),
    Opaque(Opaque),
    Quot(Quot),
    Inductive(Inductive),
}

#[derive(Deserialize)]
#[serde(field_identifier, rename_all = "camelCase")]
enum Key {
    In,
    Il,
    Ie,
    Meta,
    Str,
    Num,
    Succ,
    Max,
    Imax,
    Param,
    Bvar,
    Sort,
    Const,
    App,
    Lam,
    ForallE,
    LetE,
    Proj,
    NatVal,
    StrVal,
    Axiom,
    Def,
    Thm,
    Opaque,
    Quot,
    Inductive,
}

impl<'de> Deserialize<'de> for Record<'de> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct RecordVisitor;

        impl<'de> Visitor<'de> for RecordVisitor {
            type Value = Record<'de>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an export record")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut id = None;
                let mut payload = None;
                while let Some(key) = map.next_key::<Key>()? {
                    let space = match key {
                        Key::In => Some(Space::Name),
                        Key::Il => Some(Space::Level),
                        Key::Ie => Some(Space::Expr),
                        _ => None,
                    };
                    if let Some(space) = space {
                        if id.replace((space, map.next_value()?)).is_some() {
                            return Err(A::Error::custom("record with two identifiers"));
                        }
                        continue;
                    }
                    let value = match key {
                        Key::In | Key::Il | Key::Ie => unreachable!("handled above"),
                        Key::Meta => Payload::Meta(map.next_value()?),
                        Key::Str => Payload::Str(map.next_value()?),
                        Key::Num => Payload::Num(map.next_value()?),
                        Key::Succ => Payload::Succ(map.next_value()?),
                        Key::Max => Payload::Max(map.next_value()?),
                        Key::Imax => Payload::IMax(map.next_value()?),
                        Key::Param => Payload::Param(map.next_value()?),
                        Key::Bvar => Payload::BVar(map.next_value()?),
                        Key::Sort => Payload::Sort(map.next_value()?),
                        Key::Const => Payload::Const(map.next_value()?),
                        Key::App => Payload::App(map.next_value()?),
                        Key::Lam => Payload::Lam(map.next_value()?),
                        Key::ForallE => Payload::ForallE(map.next_value()?),
                        Key::LetE => Payload::LetE(map.next_value()?),
                        Key::Proj => Payload::Proj(map.next_value()?),
                        Key::NatVal => Payload::NatVal(map.next_value()?),
                        Key::StrVal => Payload::StrVal(map.next_value()?),
                        Key::Axiom => Payload::Axiom(map.next_value()?),
                        Key::Def => Payload::Def(map.next_value()?),
                        Key::Thm => Payload::Thm(map.next_value()?),
                        Key::Opaque => Payload::Opaque(map.next_value()?),
                        Key::Quot => Payload::Quot(map.next_value()?),
                        Key::Inductive => Payload::Inductive(map.next_value()?),
                    };
                    if payload.replace(value).is_some() {
                        return Err(A::Error::custom("record with two payloads"));
                    }
                }
                let payload = payload.ok_or_else(|| A::Error::custom("record without payload"))?;
                Ok(Record { id, payload })
            }
        }

        deserializer.deserialize_map(RecordVisitor)
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Meta {
    #[serde(rename = "exporter")]
    pub _exporter: NamedVersion,
    pub format: Version,
    pub lean: Lean,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NamedVersion {
    #[serde(rename = "name")]
    pub _name: String,
    #[serde(rename = "version")]
    pub _version: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Version {
    pub version: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lean {
    pub githash: String,
    pub version: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StrName<'a> {
    pub pre: u32,
    #[serde(borrow)]
    pub str: Cow<'a, str>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NumName {
    pub pre: u32,
    pub i: u64,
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

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Binder {
    pub name: u32,
    pub binder_info: BinderInfo,
    #[serde(rename = "type")]
    pub ty: u32,
    pub body: u32,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LetE {
    pub name: u32,
    pub nondep: bool,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub body: u32,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Proj {
    pub type_name: u32,
    pub idx: u32,
    #[serde(rename = "struct")]
    pub value: u32,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Axiom {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub is_unsafe: bool,
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Safety {
    Safe,
    Unsafe,
    Partial,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Def {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub hints: Hints,
    pub safety: Safety,
    pub all: Vec<u32>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Thm {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub all: Vec<u32>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Opaque {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub is_unsafe: bool,
    pub all: Vec<u32>,
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Quot {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub kind: QuotKind,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Inductive {
    pub types: Vec<InductiveType>,
    pub ctors: Vec<Constructor>,
    pub recs: Vec<Recursor>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct InductiveType {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
    pub is_unsafe: bool,
    pub all: Vec<u32>,
    pub ctors: Vec<u32>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Constructor {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub induct: u32,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
    pub is_unsafe: bool,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Recursor {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub k: bool,
    pub is_unsafe: bool,
    pub all: Vec<u32>,
    pub rules: Vec<RecursorRule>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecursorRule {
    pub ctor: u32,
    pub nfields: u32,
    pub rhs: u32,
}
