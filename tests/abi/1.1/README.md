# ABI 1.1 reference files

LLVTP 0.2.0 adds `rocq` revision 1 and `agda` revision 1. These files
extend the [ABI 1.0 record](../1.0) and keep its container and IR formats.
Keep the record intact when extending the ABI or adding a new revision.

- `llvtp.h` and `v1.symbols` are the C header and the statuses and functions
  of the shared library. The [C client](../../../crates/llvtp-capi/tests/c/profiles.c)
  uses both this header and the current header.
- `THEORY-LIBRARY.llvtp` is the container produced by importing the corresponding
  [reference export](../../fixtures) with `--theory THEORY`. The lower-case
  library names are `transport`, `natural` and `lists`.
- `.digest` contains the module digest followed by a newline. `.cert` is
  the version 1 certificate from Rocq 9.3.1 or Agda 2.9.0.
- `.decls` records one declaration per line in module order. Each line
  gives the name followed by the exact, semantic, closure and semantic
  closure digests, in the order printed by `llvtp info --decl NAME`.
  Constructors share the entry of their inductive type.

The [kernel tests](../../../crates/llvtp-kernel/tests/profiles.rs) read and
rewrite these bytes, compare the digests and validate the certificates
without calling a prover. [scripts/results.sh](../../../scripts/results.sh)
rebuilds the exports and reruns the real checks. It writes only temporary
results and prints checksums for the cross-platform comparison.
