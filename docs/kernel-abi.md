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

The interface is for Lean 4. Its checkers are `leanchecker`, `llvtp` and `nanoda`, and any
other name gives `LLVTP_E_UNAVAILABLE`. The drafts for other theories are not part of it.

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

[tests/abi/1.0](../tests/abi/1.0) has the header and the list of functions and statuses
as they were frozen. A test compiles a client with that header and runs it with the
current library, once for each of Lean 4.35.0, 4.36.0 and 4.37.0.

The file name of the shared library does not contain the version. Packages should add
the major version, for example as `libllvtp.so.1`.

ABI 1.0 is frozen since LLVTP 0.1.0, the first release. Earlier commits have an ABI 1.0
without the questions about terms and the checker `llvtp`. It was never released.

## Questions about terms

`llvtp_check_type_v1`, `llvtp_check_proof_v1` and `llvtp_check_defeq_v1` ask about
single terms that use the constants of an environment. They need the report of a check
that accepted this environment:

```c
llvtp_report *report;
if (llvtp_check_v1(env, &options, &report) != LLVTP_OK) return 1;
if (llvtp_check_proof_v1(env, report, NULL, LLVTP_FORMAT_LEAN4_EXPORT,
                         statement, proof) == LLVTP_OK) puts("proved");
```

The report stands for the declarations that were checked, under the revision that they
were checked for, and for the axioms that were permitted. It fits every environment
with the same declarations and none with others, so importing another module makes a
new check necessary. The checkers of that report are not looked at: if they were
allowed to have another revision, answers rest on that as well.

| Status | Meaning |
|---|---|
| `LLVTP_OK` | yes |
| `LLVTP_E_REJECTED` | no |
| `LLVTP_E_INCONCLUSIVE` | no answer: out of time or too large |
| `LLVTP_E_STATE` | the report does not accept this environment |
| `LLVTP_E_FORMAT` | the term is not well formed or has an unbound variable |
| `LLVTP_E_LINK` | the term has an unknown constant or another theory revision |
| `LLVTP_E_REFUSED` | the term rests on an axiom that the check did not permit |

[LLVTP's own checker](lean4-checker.md#questions-about-single-terms) gives the answers.
That page also describes how terms are written.
