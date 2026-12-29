#!/usr/bin/env bash
# Ravel Project, various models
# Generate and verify the standalone single-file monolith for unconditional
# modularity of abelian surfaces over Q.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-SurfaceModularityMonolith.lean}
tmp=$(mktemp)
trap 'rm -f "$tmp" "${tmp}.ext"' EXIT
lake env lean --run scripts/ImportClosure.lean "$PWD" \
  Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceUnconditionalModularity \
  > "$tmp" 2> "${tmp}.ext"
if grep -vE '^external (Mathlib|Init|Std)(\.|$)' "${tmp}.ext"; then
  echo "Unexpected external import in surface modularity closure" >&2
  exit 1
fi
diff -u scripts/surface_modularity_closure.txt "$tmp"
python3 scripts/assemble_surface_monolith.py scripts/surface_modularity_closure.txt "$out"
lake env lean -j 5 -DautoImplicit=false "$out"
