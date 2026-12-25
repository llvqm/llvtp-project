pub(crate) mod leanchecker;
pub(crate) mod nanoda;

/// Keeps messages readable; proofs in error output can be very long.
fn excerpt(text: &str) -> String {
    const MAX: usize = 1000;
    match text.char_indices().nth(MAX) {
        None => text.to_owned(),
        Some((end, _)) => format!("{}…", &text[..end]),
    }
}
