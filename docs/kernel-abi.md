# Kernel ABI

[llvtp.h](../crates/llvtp-capi/include/llvtp.h) is the specification of the C
interface. `cargo build --release -p llvtp-capi` builds a shared and a static
library named `llvtp`.

## Rules

- Every function returns a status. Status values are never reused.
- `llvtp_check_v1` returns `LLVTP_OK` only if the module was accepted. A caller
  that looks at nothing but the status cannot mistake a failure for a proof.
- Handles are opaque, and data crosses the boundary as pointer and length. Memory
  layout inside the library is not part of the ABI.
- A function never changes its signature. A new one gets the suffix `_v2`, and
  the old one stays.
- Option structs begin with their size, so that fields can be added at the end.
  An older library accepts a longer struct if the additional fields are zero, and
  otherwise fails instead of ignoring what was asked. A newer library takes the
  fields that a shorter struct lacks as zero.
- Panics do not cross the boundary; they become `LLVTP_E_INTERNAL`. Running out
  of memory still ends the process.

[v1.symbols](../crates/llvtp-capi/abi/v1.symbols) records all statuses and
functions. A test compares it with the library and the header.

## Versions

The ABI is a draft (0.2) and may change without notice. It will become 1.0 when it
has been used with several Lean versions; see the [roadmap](roadmap.md). From then
on, functions and statuses are only added within a major version.

Changes in 0.2:

- An environment can hold several modules. `llvtp_env_import_v1` links new ones to
  those already there instead of failing with `LLVTP_E_STATE`.
- `LLVTP_E_LINK` says that modules do not fit together.
- `llvtp_env_import_file_v1` and `llvtp_export_file_v1` work on files without
  holding them in memory. An environment keeps its modules in a temporary file.
- `llvtp_env_options_v1` has the new field `max_memory`.

## Reserved

`llvtp_check_type_v1`, `llvtp_check_proof_v1` and `llvtp_check_defeq_v1` are
reserved for questions about single terms. The external checkers used now cannot
answer them, and a signature that nothing implements should not be frozen.
