//! Text from files that people get to see.

use std::borrow::Cow;

/// Characters that a terminal acts on instead of showing them, or that change how
/// others are shown: control characters other than the tab, marks for the direction of
/// text, and characters that cannot be seen.
fn is_hidden(c: char) -> bool {
    (c.is_control() && c != '\t')
        || matches!(c, '\u{61c}' | '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}')
        || matches!(c, '\u{2060}'..='\u{206f}' | '\u{feff}' | '\u{fff9}'..='\u{fffb}')
        || matches!(c, '\u{e0000}'..='\u{e007f}')
}

/// Text that is safe to show as one line. Characters that would not be seen, or that
/// could move what is seen, are written like `\u{1b}`.
///
/// Everything in a module is the choice of whoever made it. Without this, a file could
/// make a terminal show another answer than the one it got.
pub fn printable(text: &str) -> Cow<'_, str> {
    if !text.chars().any(is_hidden) {
        return Cow::Borrowed(text);
    }
    let mut out = String::with_capacity(text.len() + 16);
    for c in text.chars() {
        if is_hidden(c) { out.extend(c.escape_unicode()) } else { out.push(c) }
    }
    Cow::Owned(out)
}

/// Like [`printable`] for a message that can have several lines. All but the first are
/// indented, so none of them can pass for a line of its own. To do this twice makes no
/// difference.
pub fn printable_lines(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for (at, line) in text.trim_end_matches('\n').split('\n').enumerate() {
        if at > 0 {
            out.push('\n');
            if !line.is_empty() && !line.starts_with("  ") {
                out.push_str("  ");
            }
        }
        out.push_str(&printable(line));
    }
    out
}
