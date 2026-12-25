#!/bin/bash
# Regenerates core-*, rules-*, nested-*, attacks-* and witness-*.ndjson in tests/fixtures
# from the installed Lean toolchains.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
pids=()
for version in 4.35.0 4.36.0 4.37.0; do
    # `sorryAx` is there as an axiom that nothing depends on.
    scripts/lean_export.sh "$version" "tests/fixtures/core-$version.ndjson" Init \
        Nat.add Nat.sub_self funext propext Classical.choice List.map_id \
        PSigma.casesOn Lean.opaqueId sorryAx &
    pids+=($!)
done
# Usage: witnesses VERSION [CONSTANT FIXTURE]...
witnesses() {
    local version=$1 lib="$work/$1"
    shift
    mkdir "$lib"
    "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$version/bin/lean" \
        -o "$lib/Witnesses.olean" tests/fixtures/witnesses.lean >&2
    while [ $# -gt 0 ]; do
        LEAN_PATH="$lib" scripts/lean_export.sh "$version" \
            "tests/fixtures/witness-$2.ndjson" Witnesses "$1"
        shift 2
    done
}
witnesses 4.36.0 accTheorem acc-theorem accIntro acc-intro &
pids+=($!)
witnesses 4.37.0 partialEta partial-eta propEta prop-eta &
pids+=($!)
# Usage: all VERSION FILE PREFIX
#
# Exports what a file declares under a prefix, which is a name as a term of Lean.
all() {
    local version=$1 file=$2 prefix=$3 lib="$work/$2-$1" name names=()
    local lean="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$version/bin/lean"
    mkdir "$lib"
    "$lean" -o "$lib/Fixture.olean" "tests/fixtures/$file.lean" >&2
    cat >"$lib/names.lean" <<LEAN
import Fixture
import Lean
run_cmd do
  let env ← Lean.getEnv
  for name in env.header.moduleData[(env.getModuleIdx? \`Fixture).get!.toNat]!.constNames do
    if ($prefix).isPrefixOf name then IO.println name
LEAN
    # Without what Lean defines for its own use.
    while IFS= read -r name; do
        names+=("$name")
    done < <(LEAN_PATH="$lib" "$lean" "$lib/names.lean" | LC_ALL=C sort | grep -vE \
        'izeOf|_private|noConfusion|injEq|\.inj$|_unsafe_rec|_sunfold|\.eq_|\._f$|below|brecOn|casesOn|recOn|ctorIdx|ctorElim|toCtorIdx|_flat_ctor|_default|_inherited|\.elim$|ofNat|match_')
    LEAN_PATH="$lib" scripts/lean_export.sh "$version" \
        "tests/fixtures/$file-$version.ndjson" Fixture "${names[@]}"
}
all 4.37.0 rules Lean.Name.anonymous &
pids+=($!)
all 4.37.0 nested '`Nested' &
pids+=($!)
# Lean makes types that may not exist only if they are `unsafe`. The attacks claim
# that they are not.
attacks() {
    EXPORT_UNSAFE=1 all 4.37.0 attacks '`Attack'
    sed -i.bak 's/"isUnsafe":true/"isUnsafe":false/g' tests/fixtures/attacks-4.37.0.ndjson
    rm tests/fixtures/attacks-4.37.0.ndjson.bak
}
attacks &
pids+=($!)
for pid in "${pids[@]}"; do wait "$pid"; done
