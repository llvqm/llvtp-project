#!/bin/bash
# Usage: agda_export.sh OUTPUT SOURCE.agda NAME...
#
# Checks a file that needs only Agda's own library, and exports what Agda has of the
# definitions with these names and of all that they need. The names are those in the
# file, such as `transport`. The output does not contain the source.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
prefix=$(cd "${AGDA_PREFIX:-$HOME/.local/share/llvtp/agda-2.9.0}" && pwd -P)
version=$("$prefix/bin/agda" --numeric-version)
if [[ $version != 2.9.0 ]]; then
    echo "Agda 2.9.0 required, found $version" >&2
    exit 1
fi
if [[ ! -f "$prefix/share/$version/lib/prim/Agda/Primitive.agda" ]]; then
    echo "Agda data files are missing in $prefix/share" >&2
    exit 1
fi
output=$1
source=$2
shift 2
library=$(basename "$source" .agda)
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
mkdir "$work/home"
# Agda would look for a file like this in the directories above, and keep results there.
echo "include: ." >"$work/llvtp.agda-lib"
cp "$source" "$root/agda/LlvtpExport.agda" "$work"
names=""
for name in "$@"; do
    names+="quote $library.$name ∷ "
done
cat >"$work/LlvtpRun.agda" <<EOF
module LlvtpRun where
open import Agda.Builtin.List
open import Agda.Builtin.Unit
import LlvtpExport
import $library
_ : ⊤
_ = LlvtpExport.export "$version" (${names}[])
EOF
if ! (cd "$work" && env -i HOME="$work/home" AGDA_DIR="$work/home" PATH=/usr/bin:/bin \
    Agda_datadir="$prefix/share" "$prefix/bin/agda" --no-libraries --no-default-libraries LlvtpRun.agda) \
    >"$work/messages"; then
    grep -v '^llvtp:' "$work/messages" >&2
    exit 1
fi
sed -n 's/^llvtp://p' "$work/messages" >"$work/export.ndjson"
cp "$work/export.ndjson" "$output"
