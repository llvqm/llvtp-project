#!/bin/bash
# Usage: verify.sh OUTPUT
#
# Compiles the proofs in verification/ and writes to the directory OUTPUT, which
# must exist:
#
#   verified/*.txt   test vectors, which belong in tests/fixtures/verified
#   proofs.ndjson    a Lean export of the theorems in verification/theorems.txt
#
# A warning is an error, so there is no `sorry`. Nothing is downloaded: the
# proofs use only what comes with Lean.
set -euo pipefail
output=$(cd "$1" && pwd)
cd "$(dirname "$0")/.."
version=$(sed -n 's/^leanprover\/lean4:v//p' verification/lean-toolchain)
lean="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$version/bin/lean"
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
export LEAN_PATH="$work"
mkdir "$work/Verification"
compile() {
    "$lean" -DwarningAsError=true -R verification -o "$work/$1.olean" "verification/$1.lean"
}
pids=()
for module in Level Number Substitute; do
    compile "Verification/$module" &
    pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
compile Verification
mkdir -p "$output/verified"
"$lean" -DwarningAsError=true --run verification/Vectors.lean "$output/verified"
theorems=()
while read -r theorem; do theorems+=("$theorem"); done <verification/theorems.txt
scripts/lean_export.sh "$version" "$output/proofs.ndjson" Verification "${theorems[@]}"
