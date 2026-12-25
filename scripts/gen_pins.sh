#!/bin/bash
# Prints [[pin]] tables for theories/lean4.toml, computed from the installed
# Lean toolchains. Only run this against toolchains you trust: the pins define
# what the names below are supposed to mean.
#
# The primitives are the constants that a checker recognises by name, taken
# from type_checker.cpp, inductive.cpp and quot.cpp in Lean and from NameCache
# in nanoda. Not among them are optParam, autoParam, outParam and semiOutParam; see
# "Pins" in docs/theory-abi.md.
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
versions=(4.35.0 4.36.0 4.37.0)
for version in "${versions[@]}"; do
    {
        scripts/lean_export.sh "$version" "$work/$version.ndjson" Init "${primitives[@]}" "${axioms[@]}"
        target/release/llvtp info "$work/$version.ndjson" | sed -n 's/^theory lean4 revision //p' >"$work/$version.revision"
        target/release/llvtp info "$work/$version.ndjson" "${decls[@]}" >"$work/$version.txt"
    } &
    pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
inputs=()
for version in "${versions[@]}"; do
    inputs+=("revision=$(cat "$work/$version.revision")" "$work/$version.txt")
done
awk '
    /^[a-z]/ { name = $2 }
    $1 == "semantic-closure" {
        if ((name, revision) in pinned) {
            if (pinned[name, revision] == $2) next
            print name " differs between releases of revision " revision >"/dev/stderr"
            failed = 1
            exit 1
        }
        pinned[name, revision] = $2
        key = name SUBSEP $2
        if (!(key in revisions)) { order[++count] = key; revisions[key] = revision }
        else revisions[key] = revisions[key] ", " revision
    }
    END {
        if (failed) exit 1
        axioms["propext"]; axioms["Classical.choice"]; axioms["Quot.sound"]
        for (i = 1; i <= count; i++) {
            split(order[i], part, SUBSEP)
            role = (part[1] in axioms) ? "axiom" : "primitive"
            printf "\n[[pin]]\nrole = \"%s\"\nname = \"%s\"\nrevisions = [%s]\ndigest = \"%s\"\n", \
                role, part[1], revisions[order[i]], part[2]
        }
    }
' "${inputs[@]}"
