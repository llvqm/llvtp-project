//! The `llvtp` command-line tool.
#![forbid(unsafe_code)]

mod args;
mod commands;

use std::process::ExitCode;

const USAGE: &str = "\
Usage: llvtp COMMAND

  import EXPORT -o FILE [OPTIONS]    Convert a prover export (or `-`) to modules
  export FILE... [-o EXPORT]         Write a Lean export or Rocq or Agda source
  check FILE... [OPTIONS]            Check all proofs
  term type TERM FILE... [-o TYPE]   Check a term and write its type
  term proof STATEMENT PROOF FILE... Check a proof of a statement
  term equal TERM TERM FILE...       Check that terms are equal by definition
  certificate FILE... CERTIFICATE    Check that a certificate still applies
  info FILE... [--decl NAME]...      Describe modules or some declarations
  diff OLD NEW                       Compare the declarations of two files

A FILE holds modules or a prover export. Use `.llvtp` or `.llp` for containers.
The format is detected from the contents. Several files are read as one
library, in the order given, so what a module imports must come before it.
`info` and `diff` also work if imports are missing.
With an explicit `--theory`, `diff` requires both inputs to use the selected
theory and a supported revision. Omit it for structural container comparisons.

A TERM is a file with a Lean export that has no declarations; the last term in
it is the one that is meant. The modules it uses are checked first.

Options of all commands:
  --theory lean4|rocq|agda
                                     Theory of the files (default lean4)
  --max-memory SIZE                  Memory for tables, such as 512M or 2G
                                     (default 1G); checkers are not included

Options of `import`:
  --base FILE                        Lean only. Refer to this file as a base
                                     (may be repeated)
  --module-terms N                   Lean only. Split after N terms
                                     (default 262144)

Options of `check` and `term`:
  --backend leanchecker|nanoda|llvtp Lean checker (may be repeated)
                                     (default leanchecker, for `term` llvtp)
  --cross-check                      Require agreement of all theory checkers
  --toolchain VERSION|DIR            Lean version or path (defaults to the
                                     producer), or a Rocq or Agda directory
  --require NAME                     Fail unless this constant is present
  --axiom NAME[=DIGEST]              Permit another axiom; write `NAME=` if the
                                     name contains `=`
  --no-default-axioms                Permit only axioms given with --axiom
  --allow-other-revision             Accept even if no checker implements the
                                     modules' own theory revision, or only
                                     ones with known gaps
  --timeout SECONDS                  Time limit for each checker (default 600)
  --certificate FILE                 Write a certificate if accepted (`check`)

Options of `certificate`:
  --allow-other-revision             Accept even if no checker that it names
                                     would have been enough for `check`

With `--theory rocq`, an EXPORT to import is what scripts/rocq_export.sh
writes, and `export` writes Rocq source. The only checker is rocq. It needs
`--toolchain DIR`, the directory that Rocq 9.3.1 was installed into, and the
exporter's directory in LLVTP_ROCQ_EXPORTER. `term` is not supported.

The same holds for `--theory agda` with scripts/agda_export.sh and Agda
2.9.0, whose directory has bin/agda and the data files in share. The only
checker is agda, and it needs no exporter.

Exit status: 0 success, 1 not accepted or different, 2 usage error, 3 other error.
";

fn main() -> ExitCode {
    match commands::run(std::env::args().skip(1).collect()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(commands::Error::Usage(message)) => {
            commands::complain(message);
            eprintln!("\n{USAGE}");
            ExitCode::from(2)
        }
        Err(commands::Error::Failed(message)) => {
            commands::complain(message);
            ExitCode::from(3)
        }
    }
}
