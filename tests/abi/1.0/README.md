# ABI 1.0

What existed when ABI 1.0 was frozen. **Never change these files.** Tests make sure
that every later 1.x version still works with them.

| File | Content |
|---|---|
| `every-kind.llvtp` | a container with every kind of node and declaration of IR 1.0; not a valid library |
| `core.llvtp` | `tests/fixtures/core-4.37.1.ndjson` in several containers |
| `core.digest` | the digest of its declarations |
| `core.cert` | a certificate for it |
| `llvtp.h` | the C header; `crates/llvtp-capi/tests/c/smoke.c` is compiled with it |

A new minor version gets a directory of its own.
