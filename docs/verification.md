# Formal verification

Parts of [LLVTP's own checker](lean4-checker.md) are described by models in Lean 4, and
the models are proved to be right. This page says what is proved and what is not. It is
a beginning: **the checker as a whole is not verified.**

## What is proved

The proofs are in [verification](../verification). They use only what comes with Lean
4.37.0. Each file follows one file of the checker, function by function.

| Model | Follows | Proved |
|---|---|---|
| [Level.lean](../verification/Verification/Level.lean) | `level.rs` | Simplified and normalised levels have the same value as before, for all values of the parameters. Levels that count as the same always have the same value. If one counts as at least as large as another, it is. |
| [Substitute.lean](../verification/Verification/Substitute.lean) | `substitute.rs` | Opening several binders at once is the same as substituting for one variable after the other. Binding variables and opening again gives the term back, and the other way round. |
| [Number.lean](../verification/Verification/Number.lean) | `nat.rs` | Comparison, addition, subtraction, multiplication by hand and with Karatsuba's method, Knuth's division, `gcd`, powers, shifts, bitwise operations and the reading of decimal digits compute what Lean's `Nat` says. The results have no leading zeros. |

[theorems.txt](../verification/theorems.txt) names the main theorems. They depend on
the axioms `propext`, `Classical.choice` and `Quot.sound` and on nothing else.

These parts were chosen because a mistake in them can make a wrong proof pass, because
their answers have a meaning that can be stated in a few lines, and because random
tests find rare cases badly. One step of Knuth's division is needed about twice in
2<sup>64</sup> divisions of random numbers.

The theorems about levels say that a "yes" is right. A "no" can be wrong: Lean's own
procedure does not find every equality, and the checker must not find more than Lean.

## How the code is connected with the models

The models are not generated from the Rust code, and the code is not generated from
them. What connects them is a test. [Vectors.lean](../verification/Vectors.lean) runs
the models on about 2,900 questions, and unit tests compare the recorded
[answers](../tests/fixtures/verified) with those of the code. They include cases that
are rare at random. As a trial we put 17 mistakes into the code, one at a time, and
the vectors found each of them. Once, by hand, we also compared 269,000 other random
questions, without finding a difference.

So the claim is: *the algorithms are right, and the code agrees with them on these
questions.* That the code agrees on all questions is not proved.

## What the models leave out

- **Sharing.** Terms and levels are trees in the models. The checker stores equal ones
  once and remembers what it did with them.
- **Limits.** The checker can stop at any point without an answer. The models do not,
  or they have a bound on the number of steps.
- **Machine integers.** Limbs are numbers below 2<sup>64</sup>, and the models take
  remainders where the code wraps around. The unit tests run with overflow checks.

## What is not modelled

- the types of terms, definitional equality and reduction,
- inductive types and their recursors, quotients,
- replacing universe parameters in terms, as opposed to levels,
- everything around the checker: the reader, the audit, the container, certificates.

For these the evidence is [comparison with other checkers](lean4-checker.md#how-it-was-tested).
Nor is it proved that Lean's rules are consistent, which is a different question.

## Checking the proofs

```bash
cargo test -p llvtp-kernel --test verification
```

This compiles the proofs, compares the vectors with the recorded ones, and has
`leanchecker`, `nanoda` and `llvtp` check the exported theorems. It needs Lean 4.37.0.

`scripts/verify.sh DIRECTORY` writes the vectors and the export to a directory. After a
change of the models, copy its `verified` directory to `tests/fixtures/verified`.

That LLVTP's own checker accepts proofs about itself is no evidence for it, since a
wrong checker might accept anything. Here it is only one of three.

The models and the proofs were written by Claude, an AI model, like the code they are
about. Lean's kernel vouches for the proofs. That the models follow the code and that
the theorems say what they should has not been reviewed by anyone.
