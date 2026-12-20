#!/usr/bin/env bash
# Ravel Project, various models
# References and scope in docs/AbelianSurfaces.md.
set -euo pipefail
cd "$(dirname "$0")/.."
out=.lake/build/surface
dest=.lake/build/lib/lean
base=Foundations/NumberTheory/AbelianSurfaces
mkdir -p "$dest/$base" "$out" .lake/build/bin
lake env lean -j 4 -DautoImplicit=false -o "$dest/$base/Local.olean" -c "$out/local.c" "$base/Local.lean"
lake env lean -j 4 -DautoImplicit=false -c "$out/main.c" Implementation/NumberTheory/SurfaceMain.lean
lake env leanc -O3 "$out/local.c" "$out/main.c" -o "$out/surface-coeff"
mv "$out/surface-coeff" .lake/build/bin/surface-coeff
if [[ ${1:-} != --runtime-only ]]; then
  scripts/build_scalar_return.sh
  lake env lean -j 4 -DautoImplicit=false -o "$dest/$base/Identities.olean" "$base/Identities.lean"
  lake env lean -j 4 -DautoImplicit=false -o "$dest/$base/Reverse.olean" "$base/Reverse.lean"
  lake env lean -j 4 -DautoImplicit=false -o "$dest/$base.olean" "$base.lean"
fi
