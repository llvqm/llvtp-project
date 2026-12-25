# Roadmap

| Version | Goal |
|---|---|
| 0.1 | Specification of the three ABIs, IR and container, Lean 4 adapter, checking with existing kernels, draft C interface |
| **0.2** | `Std` and `Lean` as well as `Init`; modules that import other modules; streaming and a memory limit |
| 0.3 | Audit of kernel changes between Lean releases, compatibility tests between them, ABI 1.0 |
| 0.4 | A type checker for the Lean 4 profile in Rust; questions about single terms |
| 0.5 | Mathlib; work on a formal verification of the checker |
| 0.6 | QDTS, with a logical framework as a second profile |
| 1.0 | Long-term compatibility |

Mathlib and the formal verification are research projects of their own.

## Open questions

- Can two Lean releases share a theory revision, and what would show it?
- The IR follows Lean. Are extension nodes enough for Rocq's `fix`, `match` and
  universe constraints, or does the core need them?
- Universe parameters are compared by name in semantic digests. Renaming one
  changes the digest although it does not change the meaning.
- Should certificates be signed, and by whom?
