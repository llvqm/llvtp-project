use crate::commands::Error;

/// Command-line words after the command name.
pub struct Args {
    words: Vec<String>,
}

impl Args {
    pub fn new(words: Vec<String>) -> Self {
        Self { words }
    }

    pub fn has(&self, name: &str) -> bool {
        self.words.iter().any(|word| word == name)
    }

    /// Removes a flag and says whether it was there.
    pub fn flag(&mut self, name: &str) -> bool {
        let before = self.words.len();
        self.words.retain(|word| word != name);
        self.words.len() != before
    }

    /// Removes every `name VALUE` and returns the values.
    pub fn values(&mut self, name: &str) -> Result<Vec<String>, Error> {
        let mut values = Vec::new();
        while let Some(at) = self.words.iter().position(|word| word == name) {
            if at + 1 == self.words.len() {
                return Err(Error::Usage(format!("{name} needs a value")));
            }
            values.push(self.words.remove(at + 1));
            self.words.remove(at);
        }
        Ok(values)
    }

    /// Like [`values`](Self::values) for an option that may be given once.
    pub fn value(&mut self, name: &str) -> Result<Option<String>, Error> {
        let mut values = self.values(name)?;
        let value = values.pop();
        if !values.is_empty() {
            return Err(Error::Usage(format!("{name} was given more than once")));
        }
        Ok(value)
    }

    /// Returns the remaining words, of which there must be at least `least`.
    pub fn files(self, least: usize) -> Result<Vec<String>, Error> {
        let option = self.words.iter().find(|word| word.starts_with('-') && *word != "-");
        if let Some(option) = option {
            return Err(Error::Usage(format!("unknown option {option}")));
        }
        let count = self.words.len();
        if count < least {
            return Err(Error::Usage(format!("expected {least} file names, found {count}")));
        }
        Ok(self.words)
    }

    /// Like [`files`](Self::files) for exactly `N`.
    pub fn positional<const N: usize>(self) -> Result<[String; N], Error> {
        self.files(N)?.try_into().map_err(|files: Vec<String>| {
            Error::Usage(format!("expected {N} file names, found {}", files.len()))
        })
    }
}
