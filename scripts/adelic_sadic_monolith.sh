#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-AdelicSadicMonolith.lean}
mapfile -t names < <(awk '/^#print axioms / {print $3}' scripts/AdelicSadicAxioms.lean)
lake env lean --run scripts/PisotSingleFile.lean scripts/adelic_sadic_closure.txt \
  'RavelLeanLib v0.3.0 · Adelic common-matrix S-adic theorems
Ravel Project, various models. Based on the common-matrix manuscript directed by Dan Rust.' \
  "${names[@]}" > "$out"
lake env lean -j 5 "$out"
