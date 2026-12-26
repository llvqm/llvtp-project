# Architecture

## Three ABIs

What has to stay stable is split into three contracts with separate versions.

| ABI | Fixes | Version |
|---|---|---|
| [Proof ABI](proof-abi.md) | how proofs are stored and identified | container ABI 1.0, IR 1.0 |
| [Theory ABI](theory-abi.md) | which rules a proof is checked under | theory name and revision, such as `lean4` 3 |
| [Kernel ABI](kernel-abi.md) | how programs call LLVTP | C ABI 1.1 |

Version 0.2.0 adds `rocq` and `agda` revision 1 and extends the C interface.
It preserves the contracts of 0.1.0 for Lean and existing C clients.
CLI options and Rust APIs can still change.

They are separate because they fail separately. If a kernel turns out to be
unsound, its proofs must stop being believed while the files stay readable. If
the container format changes, no proof becomes wrong. **Being able to read a
module never implies that its proofs are valid.**

## Theory profiles

The IR has no typing rules. It knows names, universe levels, terms with
binders and declarations, enough to store them, share them and check that
nothing refers to something undefined. The rules belong to a *theory profile*:
a [manifest](../crates/llvtp-theory/theories) that says which node
kinds a theory uses and which checkers implement it, plus the checkers.

The alternative would have been one logical framework, such as the λΠ-calculus
modulo rewriting, in which every theory is encoded. Lean's definitional equality
(proof irrelevance, structure eta, literals) is hard to encode there, and what
follows from acceptance would be a statement about the encoding. With a native
checker per theory, acceptance is directly a statement about that theory.
A framework can still be added as one more profile, and is planned for QDTS.

Terms and declarations that only one theory has, such as Rocq's `fix` and
`match`, go into extension nodes. [Rocq](rocq-profile.md) uses them for both and
for definitions with universe constraints. [Agda](agda-profile.md) uses them
for definitions by clauses, patterns, lambdas and levels.

## Crates

| Crate | Role |
|---|---|
| `llvtp-ir` | IR, canonical form, digests, container, linking |
| `llvtp-theory` | manifests, audit of axioms and built-in constants |
| `llvtp4lean` | Lean 4 export reader and writer |
| `llvtp-source` | what writers of source and readers of exports have in common |
| `llvtp4rocq` | reader of Rocq exports and writer of Rocq source |
| `llvtp4agda` | reader of Agda exports and writer of Agda source |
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
2. The manifest identifies the producer and revision. Only known producers can
   trigger a toolchain lookup. A caller supplies the directories of Rocq, its
   exporter and Agda explicitly. Version probes can run before the audit.
3. The [audit](theory-abi.md#audit) checks each module. A violation prevents
   proof checking. Each checker must be known and unrevoked. By default at least
   one must [implement](theory-abi.md#checkers) the revision without gaps.
4. External checkers receive input written **from the IR**. LLVTP's own
   [Lean checker](lean4-checker.md) works on it directly. For Rocq and Agda the
   input is a single source library. A successful check also requires a fresh
   export with the same declaration names and semantic closure digests.
   This puts both directions of those adapters inside the
   [trust boundary](trust-boundary.md#rocq-and-agda).
5. All requested checkers must accept. A timeout, a crash or an unfamiliar
   answer is inconclusive.

Lean exports can be processed one module at a time. The native Lean checker
retains the program. Each Rocq or Agda export produces one module and its
emitter holds the source and comparison data in memory. `Library` keeps the
digests and axioms of each declaration for linking and auditing.
