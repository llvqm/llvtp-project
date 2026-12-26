# LLVTP's own checker

`llvtp-lean4-checker` is a type checker for the [Lean 4 profile](lean4-profile.md),
written in safe Rust. As a checker it is named `llvtp` and has the version of LLVTP. It
implements revisions 1 and 3, needs no Lean toolchain, and answers
[questions about single terms](#questions-about-single-terms).

```bash
llvtp check Init.llvtp --backend llvtp
```

It is not the default. That is `leanchecker`, which is Lean's own kernel and by
definition right about Lean's rules.

## How it follows Lean

It shares no code with Lean or nanoda, but it is not a second reading of a
specification, because Lean's kernel has none. It was written after the C++ source and
applies the rules in the same order, for two reasons: another order can make a check
run forever, and definitional equality as implemented is not transitive, so a checker
that tries more finds proofs that Lean rejects. **A mistake in Lean's rules themselves
is therefore in both.** What it protects against is mistakes in their implementation.

The [differences between revisions](lean4-audit.md) are four switches in `infer.rs`.

In one place it is known to accept more. While Lean checks an inductive type, it
simplifies universe levels, and if `max` and `imax` are nested several times, it may
then not recognize that two levels are the same. LLVTP leaves the levels as they are and
accepts the type. It is a correct one, but Lean rejects it. This was only seen with
[levels made at random](wrong-proofs.md#where-they-differ).

It compares recursors with those it computes from the types, term by term, and also
what the module states about a type: the numbers of indices and nested types, and
whether it is recursive or reflexive. `leanchecker` ignores the latter.

Like the other checkers it selects built-in arithmetic by name and takes axioms as
given. Without the [audit](theory-abi.md#audit) it would accept the forged fixtures as
well.

## Limits

Reaching a limit makes a check inconclusive. It is never a rejection.

| | Limit |
|---|---|
| time | `--timeout`; one operation on large numbers is not interrupted and can take a few seconds |
| nesting | 512 MiB of stack for each of up to 8 threads |
| terms made for one declaration | 67 million, including universe levels, names, lists, texts and numbers with more than 64 bits. Large ones count as several terms. |
| size of a computed number | 1 MiB; 128 MiB in Lean |
| digits of a literal | 262,144 |
| one name, as it is shown | 1 MiB |

There is no answer after the time is over, not even if one was found.

Each entry in the table of occurrences of inductive types counts as a term while
the table is in use. A closed field type shared across many binders needs only
one visit. For an open term, the check distinguishes depths because the same
variable can refer to different parameters.

**The limits are high.** They leave room for Mathlib, and so they do for a file that is
made to cause work:

- `--timeout` begins with the checker. Reading the modules and the
  [audit](theory-abi.md#audit) come before it. Their time grows with the size of the files.
  Declarations share terms and names share text, so to find out what each declaration depends
  on can take more steps than there are entries. All modules together may take 64 steps for
  each entry and 268 million more, which is a few seconds. Mathlib needs fewer than 64.
- 67 million terms or levels take about 5 GB, and up to 8 declarations are checked at the
  same time.

For files from someone you do not trust, limit the time and memory of the whole process as
well.

The modules themselves count towards `--max-memory`, what is made while checking does
not. The peak was 870 MB for `Init`, 1.1 GB for `Init`, `Std` and `Lean` together, and
6.7 GB with Mathlib.

Most declarations need far fewer terms. In these libraries 64 need more than two million
and two more than 17 million: `CategoryTheory.instIsIsoIndCoimageImageComparison` takes
31 million, and `AlgebraicGeometry.Proj.awayι_comp_map` 24 million. A declaration near
the limit needs several gigabytes by itself.

## Questions about single terms

`llvtp term` and the [functions of the C interface](kernel-abi.md#questions-about-terms)
ask for the type of a term, whether a proof proves a statement, and whether two terms
are equal by definition. The modules are taken for granted, so an answer is worth as
much as the check that accepted them. That check can be made by any checkers.

A term is a file like a [Lean export](lean4-profile.md#reading-exports) without
declarations. This is `Nat`:

```
{"meta":{"exporter":{"name":"by hand","version":"1"},"format":{"version":"3.1.0"},"lean":{"githash":"8ace68f13a4e75a6379035dc8cb6366221ca8c1d","version":"4.37.0"}}}
{"in":1,"str":{"pre":0,"str":"Nat"}}
{"const":{"name":1,"us":[]},"ie":0}
```

```bash
llvtp term type Nat.ndjson Init.llvtp
```

The last term in the file is the one that is meant. Others may be left unused.

- Variables have to be bound within the term.
- Its constants have to be declared, and must not depend on axioms that the check did
  not permit.
- Universe parameters need no declaration. The same name in two terms is the same
  parameter.
- The type that comes back is correct but not normalised, and it has lost the names of
  its bound variables. To compare it, ask whether the two are equal.

Two terms are equal only if they also have equal types. "No" means that the procedure
of Lean's kernel does not find them equal.

## How it was tested

- `Init` of Lean 4.35.0, 4.36.0 and 4.37.0, and `Std`, `Lean` and
  [Mathlib](lean4-profile.md#size) for 4.35.0: all 864,703 constants are accepted.
- [rules.lean](../tests/fixtures/rules.lean) has a small example for each rule, which
  Lean compiled. The [witnesses](lean4-audit.md#witnesses) are judged as by the
  `leanchecker` of the revision.
- About 3,200 exports with a random change, compared with `leanchecker`: no
  difference, except where a module misstates one of the properties that `leanchecker`
  ignores.
- About 5,400 random inductive types, compared with Lean's kernel: the same verdicts,
  the same recursors, and the same reasons for rejection.
- [Wrong proofs](wrong-proofs.md), made by hand and at random, are compared with
  `leanchecker` and `nanoda`, and damaged versions of the checker show which of its rules
  these tests would miss.
- Universe levels, substitution and arithmetic are compared with models that are
  [proved to be right](verification.md).

The whole libraries were checked and the comparisons of 3,200 exports and 5,400 types
made once, by hand, on a Mac with Apple silicon. They are not part of the tests in this
repository, so CI does not repeat them on Linux. The checker was written by Claude, an AI
model. Nobody has reviewed it yet, and most of it is
[not verified](verification.md#what-is-not-modelled).
