# Architecture

## Three ABIs

What has to stay stable is split into three contracts with separate versions.

| ABI | Fixes | Version |
|---|---|---|
| [Proof ABI](proof-abi.md) | how proofs are stored and identified | container ABI 1.0, IR 1.0 |
| [Theory ABI](theory-abi.md) | which rules a proof is checked under | theory name and revision, such as `lean4` 3 |
| [Kernel ABI](kernel-abi.md) | how programs call LLVTP | C ABI 1.0 |

All three are frozen since LLVTP 0.1.0, the first release. The program and the Rust
crates are not: their options and interfaces can still change.

They are separate because they fail separately. If a kernel turns out to be
unsound, its proofs must stop being believed while the files stay readable. If
the container format changes, no proof becomes wrong. **Being able to read a
module never implies that its proofs are valid.**

## Theory profiles

The IR has no typing rules. It knows names, universe levels, terms with
binders and declarations, enough to store them, share them and check that
nothing refers to something undefined. The rules belong to a *theory profile*:
a [manifest](../crates/llvtp-theory/theories/lean4.toml) that says which node
kinds a theory uses and which checkers implement it, plus the checkers.

The alternative would have been one logical framework, such as the λΠ-calculus
modulo rewriting, in which every theory is encoded. Lean's definitional equality
(proof irrelevance, structure eta, literals) is hard to encode there, and what
follows from acceptance would be a statement about the encoding. With a native
checker per theory, acceptance is directly a statement about that theory.
A framework can still be added as one more profile, and is planned for QDTS.

Terms and declarations that only one theory has, such as Rocq's `fix` and
`match`, go into extension nodes. A [draft for Rocq](rocq-profile.md) uses them for both and
for definitions with universe constraints, and a [draft for Agda](agda-profile.md) for
definitions by clauses and for levels.

## Crates

| Crate | Role |
|---|---|
| `llvtp-ir` | IR, canonical form, digests, container, linking |
| `llvtp-theory` | manifests, audit of axioms and built-in constants |
| `llvtp4lean` | Lean 4 export reader and writer |
| `llvtp-source` | what writers of source and readers of exports have in common |
| `llvtp4rocq` | reader of Rocq exports and writer of Rocq source, a draft |
| `llvtp4agda` | the same for Agda, a draft |
| `llvtp-lean4-checker` | type checker for the Lean 4 profile |
| `llvtp-kernel` | checkers, combination of their answers, certificates, questions about terms |
| `llvtp-capi` | C interface; the only crate with `unsafe` code |
| `llvtp-cli` | the `llvtp` program |
| `llvtp-adversary` | makes [wrong proofs](wrong-proofs.md) and compares checkers; only for tests |

[rocq](../rocq) has the plugin with which Rocq exports proofs. It is not needed to build
LLVTP. [agda](../agda) has the program in Agda that does this there, which is part of
`llvtp4agda`. [verification](../verification) has [proofs in Lean](verification.md) about parts of the
type checker. They are not needed to build or use LLVTP.

## Checking

1. The modules are read one at a time, in order. This validates their structure,
   computes digests and links each to the ones before it.
2. The [audit](theory-abi.md#audit) of each module looks for what checkers would
   not notice. If it finds something, no checker is started. The Lean release that a module
   claims to be from is only looked for among the installed ones if the manifest knows it,
   and never at a path: a file must not choose which programs are started.
3. Each checker must be known and not revoked, and at least one must
   [implement](theory-abi.md#checkers) the modules' theory revision.
4. External checkers get the modules in their input format, written **from the IR**.
   [LLVTP's own checker](lean4-checker.md) works on the IR directly. A mistake in an
   importer can therefore make LLVTP store the wrong module, but not claim that
   something was checked that is not what it stored.
5. All checkers must accept. A timeout, a crash or an unfamiliar answer counts
   as "inconclusive", never as acceptance.

Except for LLVTP's own checker, which needs all terms, only one module is in memory at
a time. Of the others, `Library` keeps the digests
and axioms of each declaration, which is enough to link and audit. See
[memory](lean4-profile.md#memory) for what this means in practice.
