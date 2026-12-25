# Wrong proofs

That a checker accepts all of [Mathlib](lean4-profile.md#size) shows that it is not too
strict. It says nothing about the mistake that matters more: accepting something wrong.
A checker that accepts everything passes that test, too.

`crates/llvtp-adversary` therefore makes wrong proofs, in two ways that complement each
other, and compares what [LLVTP's own checker](lean4-checker.md), `leanchecker` and
`nanoda` say about each.

## How they are made

**By hand.** [attacks.lean](../tests/fixtures/attacks.lean) and
[attacks.rs](../crates/llvtp-adversary/src/attacks.rs) have 186 attacks. Each breaks
one rule, and many of them would prove `False` if the rule were not enforced. Those that
Lean cannot express, even with its own checks switched off, are made by changing the
export: a proof that uses itself, a proposition with two different proofs, a recursor
that computes the wrong case. [attacks.txt](../tests/fixtures/attacks.txt) has the reason
for which each one fails, so that it is seen when an attack is rejected for something
else than what it tries.

**At random.** Every case has a number, from which it can be made again.

| Kind | What it is | Known to be wrong |
|---|---|---|
| `damage` | a correct declaration with one change: another variable, constant, level or argument, or something else recorded about an inductive type | no |
| `programs` | an equation between two small programs, claimed to hold by computation | if the values differ |
| `universes` | an equation between two universe levels, or a type with a field from a universe that may be too large for it | if it fails for some value of the parameters |

`programs` and `universes` are computed a second time by a small evaluator that shares no
code with the checker. If it finds different values, the claim is wrong for certain, and
no checker may accept it, whatever the others say. With `damage`, only the comparison
shows a mistake: many changes do no harm, and most checkers accept those.

## What the checkers say

74,000 random cases, made from the test fixtures and from parts of `Init`, under the rules
of [revisions](theory-abi.md#revisions) 1 and 3. `leanchecker` came from Lean 4.36.0 or
4.37.0, and nanoda was version 0.4.31.

| | `damage` | `programs` | `universes` |
|---|---|---|---|
| all reject | 29,340 | 6,751 | 7,664 |
| all accept | 3,774 | 13,173 | 10,121 |
| only nanoda accepts | 267 | 0 | 1,602 |
| only LLVTP rejects, or LLVTP and nanoda | 225 | 0 | 0 |
| only Lean rejects | 0 | 0 | 613 |
| a checker gives no answer | 59 | 76 | 0 |
| cannot be read, so that no checker is asked | 335 | 0 | 0 |
| **all cases** | 34,000 | 20,000 | 20,000 |

**None of the 13,791 cases that are known to be wrong was accepted by any checker**, and
LLVTP's checker accepted nothing that Lean rejects, except for the 613 types below. The
186 attacks are all rejected by LLVTP, under both revisions, or cannot be read.
`leanchecker` accepts three of them and nanoda six.

## Where they differ

Every difference belongs to one of these groups.

- **Only nanoda accepts.** Nearly always, a universe level is written in another way and has
  the same value. LLVTP and Lean compare levels in a normal form that does not recognize
  all of these. The others are two real faults of nanoda. It does not check the rules of
  recursors well enough, which [proves `False`](#a-proof-of-false-that-nanoda-accepts), and
  in the type of an inductive type it does not notice an undeclared universe parameter
  ([nanoda_lib#79](https://github.com/ammkrn/nanoda_lib/issues/79)). We tried to prove
  `False` with the second one and did not succeed.
- **Only LLVTP rejects, or LLVTP and nanoda.** The export misstates something that
  `leanchecker` does not compare, such as whether a type is recursive.
- **Only Lean rejects.** The type is correct, but [Lean does not recognize one of its
  universe levels](lean4-checker.md#how-it-follows-lean).
- **No answer.** Programs with too much to compute, which take more than 10 seconds or more
  memory than allowed, and exports that make nanoda stop with an internal error.

The six attacks that nanoda accepts are the proof of `False`, an empty type in an
undeclared universe, a constructor with a level that is written differently, `Quot.lift`
with its universe parameters or its role exchanged, and a recursor that keeps the note
`outParam` in its type. The last three change nothing, because nanoda goes by the names of
the quotient constants and does not leave out such notes.

The three that `leanchecker` accepts are blocks of types in which one type misstates the
parameters or members of the block. Lean takes them from another type of the block, in some
blocks the first and in others the second, and does not compare the rest. LLVTP's checker
rejects these blocks, and so does the [audit](theory-abi.md#audit), before any checker is
asked.

## A proof of `False` that nanoda accepts

nanoda 0.4.17, 0.4.19 and 0.4.31, which come with Lean 4.36.0, 4.35.0 and 4.37.0, accept
a proof of `False` without any axiom. It is the attack `proof that computes the wrong
case`.

A recursor comes with rules that say what it computes. nanoda compares the rules of an
export with those it expects, but only up to definitional equality. All proofs of a
proposition are equal by definition, so for a proposition any rule passes that has the
right type. The attack lets `Or.rec` compute the wrong one of its two cases. That is
harmless as long as nothing depends on which proof one has, but `Acc.rec` reads a number
out of a proof, and so 0 = 1.

LLVTP's checker and `leanchecker` derive the rules themselves and are not affected. The
authors of nanoda had already found and repaired this
([nanoda_lib#83](https://github.com/ammkrn/nanoda_lib/issues/83),
[nanoda_lib#76](https://github.com/ammkrn/nanoda_lib/issues/76)). The releases of Lean that
LLVTP supports have older versions.

**What this means for LLVTP.** Lean's kernel is the default, and `--cross-check` needs
all three to accept, so neither lets the proof through. LLVTP 0.1.0 accepted it for modules
of Lean 4.35.0 and 4.36.0 if nanoda 0.4.31 was the only checker. Since 0.1.1 the
[manifest](theory-abi.md#checkers) lists this as a gap of all three versions, so nanoda
is not enough alone and the result is `unsupported`. Only `--allow-other-revision` still
accepts what nanoda alone accepts. **Do not use it with nanoda alone.**

## Would a mistake be noticed?

A test that finds nothing is only worth something if it would have found a mistake. To see
that, LLVTP's checker was damaged on purpose in 558 ways, one at a time: a condition always
true or always false, `&&` instead of `||`, `<` instead of `<=`. Then the same wrong proofs
were checked again.

| Damaged versions | |
|---|---|
| noticed, since an answer or a reason changes | 426 |
| only faster or slower, or too strict in a way that the correct examples do not show | 82 |
| another limit for time or size | 14 |
| a safeguard is missing, but another one catches the same mistake, or nothing can reach it | 36 |

The last three rows were told apart by reading the code, not by a test. No damaged version
is known that accepts something wrong without being noticed. There were such versions at
first, and they are the reason for about 20 of the attacks and for the types in `universes`. For
example, nothing had tested yet that a field needs *both* parts of an `imax` to be small
enough, that a proposition in a block with other types cannot be taken apart, and that a
wrong argument is found inside of a nested type.

## What this does not show

- That no wrong proof is accepted. It is a search that found none for two of the checkers.
- That a rule without an attack is enforced. The first comparison had missed two that LLVTP
  0.1.0 did not follow: a quotient type needs the usual equality, and the type of an
  inductive type must not use the reserved prefix `_nested`. It had also missed that the
  audit did not compare the parameters within a block. A review of the code found all three,
  and now there are attacks for them. Even so, 0.1.1 still accepted `_nested` in another
  place, which was only found later.
- Mistakes that all three share. LLVTP's checker was written after the source of Lean's
  kernel, and the cases were made by who wrote it, Claude, an AI model. A rule that nobody
  thought of is not attacked, except by chance.
- Anything about limits. Cases that a checker gives up on are counted as such and not
  looked at further.

## Running it

```bash
cargo run --release -p llvtp-adversary -- tests/fixtures/rules-4.37.0.ndjson --count 1000
```

This makes 1000 cases of all kinds, asks all three checkers and lists the differences.
`--alone` asks only LLVTP's checker, which needs no toolchain, and shows if it accepts
something that is known to be wrong. `--kind`, `--case` and `--save` look at single cases.
Any export of Lean can be the source of the damage, but the other kinds need some constants,
such as `Nat.gcd` or `Eq`. For an export without them, use `--kind damage`.

The exit status is only 0 if at least half of the cases of each kind were decided by all
checkers that were asked, because a comparison without answers shows nothing.

`cargo test` asks all checkers about the attacks and 300 random cases, if the toolchains
are installed. Without them it still checks that LLVTP's checker gives the same answers
as when all were compared:
[wrong-proofs.txt](../tests/fixtures/wrong-proofs.txt) has them for 8,000 random cases.
