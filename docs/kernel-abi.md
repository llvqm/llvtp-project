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

The 1.0 entry points `llvtp_env_create_v1` and `llvtp_backend_caps_v1` keep
their Lean semantics. The latter accepts `leanchecker`, `llvtp` and `nanoda`.
Use the theory-specific functions below for Rocq and Agda.

[v1.symbols](../crates/llvtp-capi/abi/v1.symbols) records all statuses and
functions. A test compares it with the library and the header.

## Versions

The current version is 1.1. `llvtp_abi_version_v1` gives the version of the loaded library, which is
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

[tests/abi/1.1](../tests/abi/1.1) adds a header, symbol list and compatibility
files for the new profiles. [profiles.c](../crates/llvtp-capi/tests/c/profiles.c)
is built against both the recorded and current headers. The 1.0 header,
constants, struct layouts and entry points are unchanged.

## Selecting a theory

ABI 1.1 adds `llvtp_env_create_for_theory_v1`, `llvtp_theory_backend_caps_v1`
and `llvtp_certificate_validate_v1`. Every theory can import and export
`LLVTP_FORMAT_CONTAINER`. The other formats are directional.

| Theory | Input to `llvtp_env_import_v1` | Output of `llvtp_export_v1` | Default checker |
|---|---|---|---|
| `lean4` | `LLVTP_FORMAT_LEAN4_EXPORT` | `LLVTP_FORMAT_LEAN4_EXPORT` | `leanchecker` |
| `rocq` | `LLVTP_FORMAT_ROCQ_EXPORT` | `LLVTP_FORMAT_ROCQ_SOURCE` | `rocq` |
| `agda` | `LLVTP_FORMAT_AGDA_EXPORT` | `LLVTP_FORMAT_AGDA_SOURCE` | `agda` |

File functions use the same formats. The new constructor requires a theory,
rejects foreign containers at import and copies all paths. Use a trusted
`toolchain` directory in the check options for Rocq and Agda. Only Rocq
uses `rocq_exporter`, the directory built by `scripts/rocq_exporter.sh`.
Set it during creation if checking is needed. Import, export and certificate
validation work without installed provers.

This C11 example checks an Agda export and validates the in-memory
certificate. The caller supplies UTF-8 paths as borrowed `llvtp_str` values.

```c
#include <llvtp.h>

llvtp_status check_agda(llvtp_str file, llvtp_str prefix) {
    llvtp_theory_options_v1 theory = {
        .struct_size = sizeof(theory),
        .theory = {(const uint8_t *)"agda", 4},
    };
    llvtp_check_options_v1 options = {
        .struct_size = sizeof(options),
        .toolchain = prefix,
    };
    llvtp_env *env = NULL;
    llvtp_report *report = NULL;
    llvtp_str cert;
    llvtp_status result = llvtp_env_create_for_theory_v1(&theory, NULL, &env);
    if (result == LLVTP_OK)
        result = llvtp_env_import_file_v1(env, LLVTP_FORMAT_AGDA_EXPORT, file);
    if (result == LLVTP_OK) result = llvtp_check_v1(env, &options, &report);
    if (result == LLVTP_OK) result = llvtp_report_certificate_v1(report, &cert);
    if (result == LLVTP_OK) result = llvtp_certificate_validate_v1(env, cert);
    llvtp_report_free_v1(report);
    llvtp_env_free_v1(env);
    return result;
}
```

Query capabilities using `llvtp_theory_backend_caps_v1` before running a
checker. This looks up the checker in the profile without testing the
installation. Unknown theories give `LLVTP_E_THEORY`. Checkers outside the
chosen profile give `LLVTP_E_UNAVAILABLE`. Wrong formats or directions give
`LLVTP_E_ARGUMENT`. Failed imports roll back the entire call.

If `llvtp_check_v1` sets a report, read its diagnostics and free it even
on rejection. Otherwise inspect the environment diagnostics. Certificate
bytes are borrowed from the report and must be copied before freeing it.
The validator compares the module digest and theory, repeats the audit and
enforces checker qualification and revocation. It never checks proofs.
Only use [certificates](theory-abi.md#certificates) from trusted sources.

## Questions about terms

This interface is specific to Lean. Rocq and Agda return `LLVTP_E_UNSUPPORTED`.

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
