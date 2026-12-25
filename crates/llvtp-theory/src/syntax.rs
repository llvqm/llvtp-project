//! Reader for the subset of TOML that manifests use: comments, `[[table]]`
//! headers and single-line `key = value` pairs with strings, integers and
//! arrays of them. Anything else is an error.

use crate::ManifestError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Value {
    String(String),
    Integer(u32),
    Array(Vec<Value>),
}

/// One `[[name]]` table, or the unnamed top-level one.
#[derive(Debug)]
pub(crate) struct Table {
    pub name: String,
    pub line: usize,
    entries: Vec<(String, Value)>,
}

impl Table {
    fn take(&mut self, key: &str) -> Option<Value> {
        let at = self.entries.iter().position(|(name, _)| name == key)?;
        Some(self.entries.swap_remove(at).1)
    }

    fn error(&self, message: String) -> ManifestError {
        ManifestError { line: self.line, message }
    }

    pub fn string(&mut self, key: &str) -> Result<String, ManifestError> {
        match self.take(key) {
            Some(Value::String(value)) => Ok(value),
            _ => Err(self.error(format!("`{key}` must be a string"))),
        }
    }

    pub fn integer(&mut self, key: &str) -> Result<u32, ManifestError> {
        match self.take(key) {
            Some(Value::Integer(value)) => Ok(value),
            _ => Err(self.error(format!("`{key}` must be an integer"))),
        }
    }

    fn array<T>(
        &mut self,
        key: &str,
        item: impl Fn(Value) -> Option<T>,
    ) -> Result<Vec<T>, ManifestError> {
        let items = match self.take(key) {
            Some(Value::Array(items)) => items.into_iter().map(item).collect(),
            _ => None,
        };
        items.ok_or_else(|| self.error(format!("`{key}` must be an array of one type")))
    }

    pub fn strings(&mut self, key: &str) -> Result<Vec<String>, ManifestError> {
        self.array(key, |item| match item {
            Value::String(value) => Some(value),
            _ => None,
        })
    }

    pub fn integers(&mut self, key: &str) -> Result<Vec<u32>, ManifestError> {
        self.array(key, |item| match item {
            Value::Integer(value) => Some(value),
            _ => None,
        })
    }

    /// Rejects keys that nobody asked for.
    pub fn finish(self) -> Result<(), ManifestError> {
        match self.entries.first() {
            None => Ok(()),
            Some((key, _)) => Err(self.error(format!("unknown key `{key}`"))),
        }
    }
}

pub(crate) fn parse(text: &str) -> Result<Vec<Table>, ManifestError> {
    let mut tables = vec![Table { name: String::new(), line: 1, entries: Vec::new() }];
    for (at, full) in text.lines().enumerate() {
        let line = at + 1;
        let error = |message: &str| ManifestError { line, message: message.to_owned() };
        let content = full.trim();
        if content.is_empty() || content.starts_with('#') {
            continue;
        }
        if let Some(header) = content.strip_prefix("[[") {
            let name = header.strip_suffix("]]").filter(|name| is_key(name));
            let name = name.ok_or_else(|| error("expected `[[name]]`"))?.to_owned();
            tables.push(Table { name, line, entries: Vec::new() });
            continue;
        }
        let (key, rest) = content.split_once('=').ok_or_else(|| error("expected `key = value`"))?;
        let key = key.trim();
        if !is_key(key) {
            return Err(error("malformed key"));
        }
        let (value, rest) = value(rest.trim_start()).ok_or_else(|| error("malformed value"))?;
        if !rest.trim_start().is_empty() {
            return Err(error("unexpected text after the value"));
        }
        let table = tables.last_mut().expect("the top-level table is always there");
        if table.entries.iter().any(|(name, _)| name == key) {
            return Err(error("repeated key"));
        }
        table.entries.push((key.to_owned(), value));
    }
    Ok(tables)
}

fn is_key(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_lowercase() || byte == b'_')
}

/// Parses one value and returns the remaining text.
fn value(text: &str) -> Option<(Value, &str)> {
    if let Some(rest) = text.strip_prefix('"') {
        let (content, rest) = rest.split_once('"')?;
        let plain = !content.chars().any(|c| c == '\\' || c.is_control());
        return plain.then(|| (Value::String(content.to_owned()), rest));
    }
    if let Some(mut rest) = text.strip_prefix('[') {
        let mut items = Vec::new();
        loop {
            rest = rest.trim_start();
            if let Some(rest) = rest.strip_prefix(']') {
                return Some((Value::Array(items), rest));
            }
            let (item, tail) = value(rest)?;
            items.push(item);
            rest = tail.trim_start();
            rest = match rest.strip_prefix(',') {
                Some(rest) => rest,
                None if rest.starts_with(']') => rest,
                None => return None,
            };
        }
    }
    let end = text.find(|c: char| !c.is_ascii_digit()).unwrap_or(text.len());
    let (digits, rest) = text.split_at(end);
    let canonical = digits == "0" || !digits.starts_with('0');
    canonical.then(|| digits.parse().ok()).flatten().map(|value| (Value::Integer(value), rest))
}
