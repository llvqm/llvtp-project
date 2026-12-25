#!/bin/bash
# Prints [[pin]] tables for theories/lean4.toml, computed from the installed
# Lean toolchains. Only run this against toolchains you trust: the pins define
# what the names below are supposed to mean.
#
# The primitives are the constants that a checker recognises by name, taken
# from type_checker.cpp, inductive.cpp and quot.cpp in Lean and from NameCache
# in nanoda.
set -euo pipefail
cd "$(dirname "$0")/.."
primitives=(
    Bool Bool.true Bool.false Nat Nat.zero Nat.succ
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
    Char Char.ofNat List List.nil List.cons String String.ofList
    Eq Eq.refl Quot Quot.mk Quot.lift Quot.ind eagerReduce
)
axioms=(propext Classical.choice Quot.sound)
cargo build --quiet --release -p llvtp-cli
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
decls=()
for name in "${primitives[@]}" "${axioms[@]}"; do decls+=(--decl "$name"); done
pids=()
revision=0
for version in 4.35.0 4.36.0 4.37.1; do
    revision=$((revision + 1))
    {
        scripts/lean_export.sh "$version" "$work/$revision.ndjson" Init "${primitives[@]}" "${axioms[@]}"
        target/release/llvtp info "$work/$revision.ndjson" "${decls[@]}" >"$work/$revision.txt"
    } &
    pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
awk '
    FNR == 1 { revision++ }
    /^[a-z]/ { name = $2 }
    $1 == "semantic-closure" {
        key = name SUBSEP $2
        if (!(key in revisions)) { order[++count] = key; revisions[key] = revision }
        else revisions[key] = revisions[key] ", " revision
    }
    END {
        axioms["propext"]; axioms["Classical.choice"]; axioms["Quot.sound"]
        for (i = 1; i <= count; i++) {
            split(order[i], part, SUBSEP)
            role = (part[1] in axioms) ? "axiom" : "primitive"
            printf "\n[[pin]]\nrole = \"%s\"\nname = \"%s\"\nrevisions = [%s]\ndigest = \"%s\"\n", \
                role, part[1], revisions[order[i]], part[2]
        }
    }
' "$work"/1.txt "$work"/2.txt "$work"/3.txt
