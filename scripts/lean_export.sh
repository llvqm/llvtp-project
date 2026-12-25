#!/bin/bash
# Usage: lean_export.sh VERSION OUTPUT MODULE [CONSTANT...]
#
# Exports constants of a Lean module with the exporter of an installed elan
# toolchain. `leanexport` finds its library through the `lean` on PATH, and it
# exits with status 0 even if it panics over a missing constant, so PATH is set
# here and any diagnostic output counts as failure. With EXPORT_UNSAFE=1, the export
# has unsafe constants as well.
set -euo pipefail
version=$1 output=$2 module=$3
shift 3
bin="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$version/bin"
errors=$(mktemp)
trap 'rm "$errors"' EXIT
args=("$module")
[ -z "${EXPORT_UNSAFE-}" ] || args=(--export-unsafe "${args[@]}")
[ $# -eq 0 ] || args+=(-- "$@")
PATH="$bin:$PATH" "$bin/leanexport" "${args[@]}" >"$output" 2>"$errors" </dev/null
if [ -s "$errors" ]; then
    cat "$errors" >&2
    exit 1
fi
