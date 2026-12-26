# Proof ABI

Container ABI 1.0 and IR 1.0 remain frozen. See [versions](#versions).

The [Rocq](rocq-profile.md#what-is-stored) and [Agda](agda-profile.md#what-is-stored)
profiles use the existing extension encoding. A tag is interpreted under
its theory and revision. For example, term tag 1 denotes a Rocq match
and an Agda level type in their respective profiles. The file format does
not select a default interpretation.

## IR

A module has metadata, tables of strings, names, levels and terms, a list of
[imports](#imports) and a list of declarations.

| Name | Level | Term | Declaration |
|---|---|---|---|
| anonymous | zero | variable (de Bruijn index) | axiom |
| string component | successor | sort | definition |
| number component | max | constant with levels | theorem |
| | imax | application | opaque |
| | parameter | lambda, pi, let | quotient primitive |
| | | natural number, string | inductive block |
| | | projection | extension |
| | | extension | |

Rules for every module:

- An entry refers only to earlier entries, so there are no cycles.
- Equal entries are stored once.
- Types and values are closed. There are no free variables or metavariables.
- A constant is imported, or declared before it is used. Only inductive blocks, extensions
  and declarations marked unsafe may mention themselves.
- No constant is declared twice, or both declared and imported.

Universe parameters are not checked for being declared. That is part of type
checking.

## Canonical form

Tables are ordered by first use: declarations are visited in order, their fields
in the order given below, and each entry comes after the entries it refers to.
Unused entries are dropped, and so are imports that no term uses. Equal modules
therefore have equal bytes, and a reader rejects a container whose tables are in
any other order.

## Imports

A module can use declarations of other modules. It names them by content, not by
file: an import consists of

- the digest of the declaration's name (for an inductive block, of its first
  type),
- its closure digest and semantic closure digest, and
- the constants of that declaration that the module uses.

Constants are in ascending order within an import, and imports are in ascending
order of their first constant.

**Linking** means reading modules in order while keeping the names, digests and
axioms of all declarations so far. It fails if

- an import is not declared by an earlier module,
- the declaration there has another digest, or does not introduce the constant,
- a constant is declared twice, or
- the theory or its revision changes.

A module therefore works only with what it was made for. Its own digests rest on
those it states for its imports, so they mean something only after linking.

## Libraries

A library is a sequence of modules that link. A file holds one or more containers,
one directly after the other. The usual extension is `.llvtp`, with `.llp` as
its short form. The CLI detects the format from the contents. Files with either
extension can be concatenated in dependency order.

```bash
cat Init.llvtp Std.llp > both.llp
```

How declarations are divided into modules has no influence on any digest. The
digest of a library is the module digest that its declarations would have as one
module. A certificate for it holds for every other division.

Containers have no field for how many follow. A file that was cut off exactly
between two of them is a valid, shorter library with another digest. To notice
that, compare the digest or name the constants you need with `--require`.

## Digests

All digests are SHA-256, written as `sha256:` and 64 lowercase hex digits. A
preimage starts with the bytes `4C 56 01` and a domain byte. Then come the tag
and fields listed under [Encoding](#encoding), where a reference is replaced by
the digest of what it refers to and a string by its length (`u64`) and bytes.
The digests of the anonymous name and of level zero cover only the prefix.

| Domain | Digest |
|---|---|
| 1, 2 | name, level |
| 3, 5 | term, declaration: *exact* |
| 4, 6 | term, declaration: *semantic* |
| 7, 8 | *closure*, *semantic closure* |
| 9 | module |
| 10 | statement (not stored) |

- **Semantic** digests leave out binder names, binder info, the `nondep` flag,
  unfolding hints and the `all` lists. Universe parameters keep their names.
- A **closure** digest covers the declaration's digest, the number of direct
  dependencies (`u32`) and, for each, the digest of its name and its own closure
  digest, sorted. The closure is over exact digests, the semantic closure over
  semantic ones. A dependency on any constant of an inductive block is a
  dependency on the block, named after its first type. For an imported
  declaration, the name and closure digest are those that the import states.
- The **module** digest covers the theory name (`u64` length and bytes), the
  revision (`u32`), the number of declarations (`u32`) and their closure digests
  in order. It does not cover who produced the module.

Two declarations with the same semantic closure digest have the same meaning, down
to every definition they rest on. Use it to pin a statement, with two things in mind:

- The digest belongs to the declaration. All constants of an inductive block share it:
  it is the same for `Bool`, `Bool.true` and `Bool.false`. So a constant is identified
  by its name together with the digest.
- Literals are not dependencies, although a checker gives them a meaning through
  constants such as `Nat.succ`, `String.ofList` or `List.cons`. The
  [pins](theory-abi.md#pins) of the theory revision fix what those are.

Exact digests depend on binder names, and those are not always the author's. See
[what varies between exports](lean4-profile.md#what-varies-between-exports).

The statement digest of a theorem is its semantic digest with the type in place of
the value. It is never stored and serves to
[compare exports](lean4-profile.md#what-varies-between-exports).

## Container

All integers are little-endian.

| Offset | Size | Header field |
|---|---|---|
| 0 | 8 | `LLVTP\r\n\x1a` |
| 8 | 2 + 2 | ABI major, minor |
| 12 | 2 + 2 | IR major, minor |
| 16 | 2 | digest algorithm: 1 for SHA-256 |
| 18 | 2 | 0 |
| 20 | 4 | number of sections |
| 24 | 8 | file length |
| 32 | 32 | digest of bytes 0–31 and the section table |

The section table follows, with 64 bytes per section: kind (`u32`), 0 (`u32`),
offset (`u64`), length (`u64`), number of entries (`u64`) and digest of the
content. Sections follow without gaps, each padded with zeros to 8 bytes.

| Kind | Content |
|---|---|
| 1 | metadata |
| 2 | strings |
| 3 | names, without the anonymous name, which has index 0 |
| 4 | levels, without zero, which has index 0 |
| 5 | terms, from index 0 |
| 6 | declarations |
| 7 | constant index: name and declaration (`u32` each), sorted by name; without imported constants |
| 8 | imports |

All eight are required, in this order. Kinds with the highest bit set are
optional, come last and are ignored by readers that do not know them.
`0x80000001` is reserved for certificates. Optional sections are protected by
their digest but are not part of the module digest.

A reader rejects unknown versions, unknown required sections, any digest that
does not match, and anything beyond its resource limits. A digest protects
against damage, not against an author with bad intentions.

## Encoding

References, counts and small numbers are `u32`, flags are `u8` with 0 or 1.
Text and payloads are a length (`u32`) and bytes; a list is a count and its
elements. Every entry except strings starts with a tag (`u8`).

| Entry | Tag and fields |
|---|---|
| metadata | theory, revision, producer name, version and commit, source format and version |
| name | 1: prefix, string · 2: prefix, number (`u64`) |
| level | 1: successor of · 2: max · 3: imax · 4: parameter name |
| variable | 0: index |
| sort | 1: level |
| constant | 2: name, levels |
| application | 3: function, argument |
| lambda, pi | 4, 5: info (`u8`), name, type, body |
| let | 6: nondep, name, type, value, body |
| natural number | 7: string of decimal digits without leading zeros |
| string | 8: string |
| projection | 9: type name, field index, value |
| extension term | 127: tag, children (number of bound variables, term), payload |

*Head* stands for name, universe parameter names and type.

| Declaration | Tag and fields |
|---|---|
| axiom | 1: head, unsafe |
| definition | 2: head, value, hint, safety (`u8`), all |
| theorem | 3: head, value, all |
| opaque | 4: head, value, unsafe, all |
| quotient | 5: head, kind (`u8`: type, constructor, lift, ind) |
| inductive block | 6: types, constructors, recursors |
| extension | 127: tag, head, terms, payload |

An import has no tag: name digest, closure digest and semantic closure digest (32
bytes each), then the list of constant names.

- Binder info: 0 default, 1 implicit, 2 strict implicit, 3 instance implicit.
- Hint: 0 opaque, 1 abbreviation, 2 regular followed by the height.
- Safety: 0 safe, 1 unsafe, 2 partial.
- Type: head, parameters, indices, nested, recursive, reflexive, unsafe, all,
  constructor names.
- Constructor: head, type name, index, parameters, fields, unsafe.
- Recursor: head, parameters, indices, motives, minors, K, unsafe, all, rules
  (constructor name, fields, right-hand side).

`layout.rs` in `llvtp-ir` is the single implementation of these orders for both
containers and digests. The test `format_is_pinned` fails when any of it changes.

## Versions

A container has an ABI version for its layout and an IR version for its content.
Within a major version:

- A module keeps its bytes and its digests. Anything that would change them needs a
  new major version.
- New kinds of terms, levels, names or declarations raise the IR minor version. New
  required sections raise the ABI minor version. Optional sections raise neither.
- A writer states the lowest versions that have everything the module uses, so a
  module does not become unreadable for older programs without a reason.
- A reader accepts its own major versions with minor versions up to its own and
  rejects everything else. It never guesses.

[tests/abi/1.0](../tests/abi/1.0) has files that were written when 1.0 was frozen,
among them parts of `Init` from Lean 4.35.0, 4.36.0 and 4.37.0. Tests read them, compare
their digests, write them again, and validate the certificates next to them. The bytes do
not depend on the system: CI runs `scripts/results.sh` on Linux (x86-64) and macOS (arm64)
and compares what it prints.

[tests/abi/1.1](../tests/abi/1.1) adds reference containers, declaration
and module digests, and certificates for `rocq` and `agda` revision 1.
The directory number records the C ABI
release that introduced these profiles. Each container still declares
container ABI 1.0 and IR 1.0. The source export formats `rocq-export` and
`agda-export` have their own independent version 1.0.

Drafts 0.1 and 0.2 of the container, which were never released, are not readable any
more. Import the export again. The digests of declarations are still the same. The
module digest is, too, except for Lean 4.36.0, whose theory revision was 2 in drafts and
is now 1.
