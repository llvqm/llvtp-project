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

Version 1.0. `llvtp_abi_version_v1` gives the version of the loaded library, which is
independent of the versions of [containers](proof-abi.md#versions).

Within major version 1, nothing that the header declares changes or disappears. Minor
versions add functions, statuses, flags and fields at the end of option structs. A
program works with every library of the same major version and an equal or higher
minor version than its header.

A caller has to be ready for statuses it does not know and must treat them as
failure. New reasons for failure can come with a minor version. What an existing
status means does not change, and `LLVTP_OK` never gets weaker.

[tests/abi/1.0/llvtp.h](../tests/abi/1.0/llvtp.h) is the header as it was frozen. A
test compiles a client with it and runs that client with the current library.

The file name of the shared library does not contain the version. Packages should add
the major version, for example as `libllvtp.so.1`.

Compared with draft 0.2, only the version, the exact meaning of
`LLVTP_CHECK_ALLOW_OTHER_REVISION` and the smallest accepted option struct are
different. The flag is no longer needed for a checker of another revision next to
one of the modules' own.

## Reserved

`llvtp_check_type_v1`, `llvtp_check_proof_v1` and `llvtp_check_defeq_v1` are
reserved for questions about single terms. The external checkers used now cannot
answer them, and a signature that nothing implements should not be frozen.
