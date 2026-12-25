//! Answers of the models in `verification/`, which are proved to be right. The
//! unit tests compare the code with them. See docs/verification.md.

/// Calls a function with each question, split into words, and its answer.
pub(crate) fn each(file: &str, mut compare: impl FnMut(&str, &mut Words<'_>, &mut Words<'_>)) {
    let path = format!("{}/../../tests/fixtures/verified/{file}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{path}: {error}"));
    let mut count = 0;
    for line in text.lines().filter(|line| !line.starts_with('#')) {
        let (question, answer) = line.split_once(" = ").expect("a question and its answer");
        let (mut question, mut answer) = (question.split(' '), answer.split(' '));
        let function = question.next().expect("a function");
        compare(function, &mut question, &mut answer);
        assert_eq!((question.next(), answer.next()), (None, None), "{line}");
        count += 1;
    }
    assert!(count > 100, "{path} has only {count} lines");
}

pub(crate) type Words<'t> = std::str::Split<'t, char>;

/// Reads the number after the first letter of a word such as `p2`.
pub(crate) fn number(word: &str) -> usize {
    word[1..].parse().unwrap_or_else(|_| panic!("{word} has no number"))
}
