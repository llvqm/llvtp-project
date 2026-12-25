# Trust boundary

When LLVTP reports a module as accepted, the claim is: *every declaration that is
not an axiom is correct under the theory of the checkers' revisions, given the
axioms listed as used.*

## What the claim rests on

- **At least one checker is right.** With `--cross-check`, a wrong acceptance needs
  the same mistake in Lean's kernel and in nanoda. They share known gaps; the
  audit covers the ones we know.
- **The list of primitives is complete.** It was taken from the sources of Lean's
  kernel and of nanoda. If a checker treats another constant specially, a module
  could misuse it.
- **The pins are right.** They were computed from installed Lean releases.
- **The writer is right.** `llvtp4lean` has to write the stored module, not some
  other one, for the checkers. Tests compare its output with Lean's.
- **The toolchain is what it says it is.** LLVTP starts the programs it finds in
  the toolchain directory. It checks the version and commit they report, not the
  files.
- SHA-256, the Rust compiler and its standard library, `sha2`, `serde`,
  `serde_json`, the operating system and the hardware.

## What it does not rest on

- **The producer of the module.** Exports and containers may come from anyone.
- **The importer.** If it misreads an export, a different module is stored and
  that one is checked. Compare the statements you care about.
- **Metadata**, beyond selecting the revision.

## What it does not say

- That a theorem says what its name suggests. Read the statement, or compare its
  semantic closure digest with one you have reviewed.
- That everything that was meant to be exported is there. Use `--require`.
- That the theory is consistent.
- Anything about how `leanchecker` and `nanoda` behave on input designed to attack
  them as programs. They run without a sandbox, with the caller's permissions.

A [certificate](theory-abi.md#certificates) adds trust in whoever wrote it.

No part of LLVTP has been formally verified.
