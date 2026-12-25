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

A review of 0.1.0 found mistakes, which are corrected:

- **A file could choose which program is started.** If no toolchain was given, LLVTP took the
  version in the file for one, and that could be a path. Now the manifest has to know the
  release.
- An axiom that was given twice, with and without a digest, could lose the digest.
- The audit did not notice if the types of a block disagreed about their parameters.
- LLVTP's own checker had [two gaps](theory-abi.md#checkers), and its limits for time and
  memory did not count large numbers.
- A failure could leave traces: in an environment without declarations, and in a
  `ModuleBuilder`.
- An export could be stored that was too large to be read again, and one with long lines
  needed more memory than allowed.
- Axioms with names such as `«with space»` or `a=b` could not be permitted for all checkers
  or on the command line.

The ABIs, digests and certificates are those of 0.1.0.

## 0.1.2

Not released yet. A file could cause much more work than the
[limits](lean4-checker.md#limits) say. None of this made a wrong proof pass.

- The audit went through a long type again for each constructor that has it, and through
  all permitted axioms for each axiom.
- Finding out what a declaration depends on went through all terms that it shares with
  others.
- Universe levels, names and sets of axioms did not count towards any limit.
- `llvtp term type` did not look at the time while it wrote a large number, and a name with
  millions of parts ended the program.
- After a failed import the environment kept the memory that the import had taken, so that
  the next one could fail as well.
- `llvtp-adversary` reported success even if there was no answer to compare.

Other mistakes were found in 0.1.1:

- LLVTP's own checker had [another gap](theory-abi.md#checkers): the reserved name `_nested` for
  an inductive type with parameters. No false statement is known to follow from it.
- It also rejected a library in which `Quot` comes before `Eq`, although the order of their
  modules says nothing.
- The audit accepted it if a type that is nested in others was called reflexive and is not.
- `llvtp-adversary` ended with a panic if an export lacks what it makes programs of, and with
  `--alone` it showed the answer of LLVTP's checker as if the others had given it, too.

**One rule has changed.** `llvtp certificate` and `Certificate::validate` refuse a certificate
if none of its checkers [would be enough](theory-abi.md#certificates) for a check today. In
0.1.1 they accepted it and left it to the reader to notice. This concerns certificates that
only name nanoda, or only LLVTP's own checker of version 0.1.0 or 0.1.1. Checkers with gaps
are still [not revoked](theory-abi.md#revocation), so next to another checker they do no harm.

The ABIs and digests are those of 0.1.0, and so is the format of certificates.

## Later

| Version | Goal |
|---|---|
| next | Rocq and Agda. Drafts for [Rocq](rocq-profile.md) and [Agda](agda-profile.md) cover equality, plain data and simple recursion |
| then | QDTS, with a logical framework as a profile |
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
- The IR follows Lean. Extension nodes were [enough](rocq-profile.md#what-came-out) for
  Rocq's `match`, `fix` and universe constraints and for [Agda's](agda-profile.md#what-came-out)
  clauses and levels, if not always natural. Are they for inductive types with parameters and
  for universe polymorphism?
- Agda has no independent checker. Is there one that could be used for the part that is
  covered?
- Universe parameters are compared by name in semantic digests. Renaming one
  changes the digest although it does not change the meaning.
- Should certificates be signed, and by whom?
