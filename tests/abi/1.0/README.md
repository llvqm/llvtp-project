# ABI 1.0

What existed when ABI 1.0 was frozen, with LLVTP 0.4.0. **Never change these files.**
Tests make sure that every later 1.x version still works with them.

| File | Content |
|---|---|
| `every-kind.llvtp` | a container with every kind of node and declaration of IR 1.0; not a valid library |
| `core-VERSION.llvtp` | the export of that name in `tests/fixtures`, in several containers |
| `core-VERSION.digest` | the digest of its declarations |
| `core-VERSION.cert` | a certificate for it, by all three checkers |
| `statement.ndjson`, `proof.ndjson` | two terms over the constants of `core-4.37.0.llvtp`, with every kind of level and term; the last term of one proves that of the other |
| `llvtp.h` | the C header; `crates/llvtp-capi/tests/c/smoke.c` is compiled with it |
| `v1.symbols` | statuses and functions of the shared library |

The versions are Lean 4.35.0, 4.36.0 and 4.37.0.

There was an earlier record, made with LLVTP 0.3 and Lean 4.37.1. That version was
never released. The record was replaced once, before the first release, so that ABI
1.0 has the questions about single terms from the start. The container
format and all digests are the same in both.

A new minor version gets a directory of its own.
