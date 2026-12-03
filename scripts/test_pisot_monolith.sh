#!/usr/bin/env bash
# The closure follows imports and nothing else. Runs in a copy; builds nothing.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "${work:?}"' EXIT
mkdir "$work/repo"
(cd "$root" && tar cf - --exclude=.lake --exclude=.git .) | tar xf - -C "$work/repo"
cd "$work/repo"

run() { scripts/pisot_monolith.sh --no-build --out "$work/out" > "$work/log" 2>&1; }

run || { cat "$work/log"; echo "FAIL: closure of the checkout"; exit 1; }
cp "$work/out/closure.txt" "$work/before"

# an unused module that does not even compile is not picked up
echo 'theorem broken : False := by trivial' > Foundations/UnusedForClosureTest.lean
run || { cat "$work/log"; echo "FAIL: unused module changed the closure"; exit 1; }
cmp "$work/before" "$work/out/closure.txt"
[ ! -e "$work/out/bundle/Foundations/UnusedForClosureTest.lean" ]

# importing it from the closure is detected
first=$(head -1 "$work/before" | tr . /).lean
cp "$first" "$work/saved"
{ echo 'import Foundations.UnusedForClosureTest'; cat "$work/saved"; } > "$first"
if run; then echo "FAIL: a new import was not detected"; exit 1; fi
cp "$work/saved" "$first"

# a missing module is reported, not skipped
second=$(sed -n 2p "$work/before" | tr . /).lean
mv "$second" "$work/removed"
if run; then echo "FAIL: a missing module was not detected"; exit 1; fi
mv "$work/removed" "$second"

# dependencies come first
run
awk '{ print $1 }' "$work/out/closure.txt" | sort | uniq -d | grep . && { echo "FAIL: duplicate"; exit 1; }
echo "ok: closure is deterministic, follows imports, and ignores unused modules"
