//! Text from files that people get to see.

use std::borrow::Cow;

/// Unicode 18 Default_Ignorable_Code_Point, the blank braille pattern, line and
/// paragraph separators, interlinear annotation controls and controls except tab.
fn is_hidden(c: char) -> bool {
    (c.is_control() && c != '\t')
        || matches!(
            c,
            '\u{ad}' | '\u{34f}' | '\u{61c}' | '\u{115f}'..='\u{1160}'
                | '\u{17b4}'..='\u{17b5}' | '\u{180b}'..='\u{180f}'
                | '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}'
                | '\u{2060}'..='\u{206f}' | '\u{2800}' | '\u{3164}'
                | '\u{fe00}'..='\u{fe0f}' | '\u{feff}' | '\u{ffa0}'
                | '\u{fff0}'..='\u{fffb}' | '\u{1bca0}'..='\u{1bca3}'
                | '\u{1d173}'..='\u{1d17a}' | '\u{e0000}'..='\u{e0fff}'
        )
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
