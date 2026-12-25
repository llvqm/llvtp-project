# Roadmap

## 0.1.0

The first release was developed in five stages. Commit messages call them v0.1 to v0.5,
and programs built from those commits report the versions 0.1.0 to 0.5.0, but none of
them was released. The release is what the tag `v0.1.0` names.

| Stage | Goal |
|---|---|
| 1 | Specification of the three ABIs, IR and container, Lean 4 adapter, checking with existing kernels, draft C interface |
| 2 | `Std` and `Lean` as well as `Init`; modules that import other modules; streaming and a memory limit |
| 3 | Audit of kernel changes between Lean releases, compatibility tests between them |
| 4 | A type checker for the Lean 4 profile in Rust; questions about single terms; ABI 1.0 |
| 5 | Mathlib; first proofs about the checker |

Certificates of the checker `llvtp` from before the release are not valid any more,
because the manifest only lists released versions. Check the module again.

## 0.1.1

- The three checkers were compared on [wrong proofs](wrong-proofs.md), and the tests
  repeat a part of it.
- nanoda is not enough alone any more, because it accepts [a proof of
  `False`](wrong-proofs.md#a-proof-of-false-that-nanoda-accepts).
- A declaration with an unused universe parameter is written so that nanoda can read it.

The ABIs, digests and certificates are those of 0.1.0.

## Later

| Version | Goal |
|---|---|
| next | QDTS, with a logical framework as a second profile |
| 1.0 | Long-term compatibility |

The [formal verification](verification.md) covers universe levels, substitution and big
numbers so far. The rest of the checker is a research project of its own.

## Open questions

- Who else reads the [kernel audit](lean4-audit.md)? One reading by one reader decides
  whether releases share a revision.
- Who reviews [LLVTP's own checker](lean4-checker.md)? Should it become the default
  after that?
- What should be verified next? Reduction and definitional equality are where mistakes
  are most likely, but a specification of them would have to be a formal account of
  Lean's type theory, on which others work.
- The models follow the Rust code by hand. Would a translation by a tool be worth
  depending on that tool?
- nanoda does not follow the rules of Lean 4.37.0. Only Lean's own kernel and LLVTP's
  checker, which was written after it, implement revision 3.
- The IR follows Lean. Are extension nodes enough for Rocq's `fix`, `match` and
  universe constraints, or does the core need them?
- Universe parameters are compared by name in semantic digests. Renaming one
  changes the digest although it does not change the meaning.
- Should certificates be signed, and by whom?
