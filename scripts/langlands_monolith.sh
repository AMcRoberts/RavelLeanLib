#!/usr/bin/env bash
# Ravel Project, various models
# Generate and verify the standalone single-file monolith for unconditional
# global GL_n Langlands reciprocity and functoriality over Q.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-LanglandsMonolith.lean}
tmp=$(mktemp)
trap 'rm -f "$tmp" "${tmp}.ext"' EXIT
lake env lean --run scripts/ImportClosure.lean "$PWD" \
  Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLnModularity \
  > "$tmp" 2> "${tmp}.ext"
if grep -vE '^external (Mathlib|Init|Std)(\.|$)' "${tmp}.ext"; then
  echo "Unexpected external import in Langlands closure" >&2
  exit 1
fi
diff -u scripts/langlands_closure.txt "$tmp"
python3 scripts/assemble_langlands_monolith.py scripts/langlands_closure.txt "$out"
lake env lean -j 5 -DautoImplicit=false "$out"
