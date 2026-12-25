# Trust boundary

When LLVTP reports modules as accepted, the claim is: *every declaration that is
not an axiom is correct under the theory of the checkers' revisions, given the
axioms listed as used.*

## What the claim rests on

- **At least one checker is right.** With `--cross-check`, a wrong acceptance needs
  the same mistake in Lean's kernel, in nanoda and in
  [LLVTP's own checker](lean4-checker.md). The last one was written after the source of
  the first, so a mistake in the rules themselves could be in both. All three share
  known gaps; the audit covers the ones we know.
- **`nanoda` must not be that one.** The versions that come with Lean 4.35.0, 4.36.0 and
  4.37.0 accept [a proof of `False`](wrong-proofs.md#a-proof-of-false-that-nanoda-accepts).
  LLVTP does not accept its answer alone, except with `--allow-other-revision`.
- **The list of primitives is complete.** It was taken from the sources of Lean's
  kernel and of nanoda. If a checker treats another constant specially, a module
  could misuse it.
- **The pins are right.** They were computed from installed Lean releases.
- **The revisions are right.** That Lean 4.35.0 and 4.36.0 have the same rules is the
  result of [reading their sources](lean4-audit.md) once. If it is wrong, a proof may
  be accepted that the other release rejects. It is still a proof under the rules of
  the release whose checker accepted it.
- **The writer is right.** `llvtp4lean` has to write the stored module, not some
  other one, for external checkers. Tests compare its output with Lean's.
- **The toolchain is what it says it is**, for external checkers. LLVTP starts the programs it finds in
  the toolchain directory. It checks the version and commit they report, not the
  files.
- SHA-256, the Rust compiler and its standard library, `sha2`, `serde`,
  `serde_json`, the operating system and the hardware.

## What it does not rest on

- **How declarations are divided into modules.** Every module states the digests of
  what it imports, and linking compares them. The audit and the checkers see the
  whole library.
- **The producer of the module.** Exports and containers may come from anyone.
- **The importer.** If it misreads an export, a different module is stored and
  that one is checked. Compare the statements you care about. This is different for the
  [drafts](#drafts-for-rocq-and-agda).
- **Metadata**, beyond selecting the revision.

## What it does not say

- That a theorem says what its name suggests. Read the statement, or compare its
  semantic closure digest with one you have reviewed.
- That everything that was meant to be exported is there. An export that stops after
  a complete line, or a library that stops after a complete module, cannot be told
  from a shorter one. Use `--require`.
- That it checked the proofs in *your* export. With `--base`, a theorem that the base
  already has [keeps the proof of the base](lean4-profile.md#what-varies-between-exports).
- That the theory is consistent.
- Anything about how `leanchecker` and `nanoda` behave on input designed to attack
  them as programs. They run without a sandbox, with the caller's permissions.
  LLVTP's own checker runs inside the calling process and has no `unsafe` code. If LLVTP is
  killed, programs that it started go on until they are done.

## Drafts for Rocq and Agda

For [Rocq](rocq-profile.md#what-to-trust) and [Agda](agda-profile.md#what-to-trust) the claim
is weaker:

- The answer comes from the prover itself. There is no checker that was written apart from it.
- The prover checks source that LLVTP writes. To see that it is about the stored proof, the
  result is exported and imported again and compared. So the answer rests on the exporter
  **and on the importer**: what both leave out is not noticed.
- Rocq and Agda were made for source from the user. Here they read source that follows from the
  file, without a sandbox and without a limit for memory. Only plain names, and terms that
  LLVTP knows, are written into it.

## Single terms

An answer to a [question about terms](lean4-checker.md#questions-about-single-terms)
rests on the check of the modules, with everything above, and on LLVTP's own checker
alone. No second checker confirms it. If that matters, make the proof a declaration of
a module and check that.

A [certificate](theory-abi.md#certificates) adds trust in whoever wrote it.

Models of three parts of LLVTP's own checker are [proved to be right](verification.md).
That the code agrees with them is tested and not proved. Nothing else in LLVTP has been
formally verified.
