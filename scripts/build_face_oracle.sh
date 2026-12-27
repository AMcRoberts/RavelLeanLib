#!/usr/bin/env bash
# Verify the expanded-word comparison, generate C, and link the native tool.
set -euo pipefail
cd "$(dirname "$0")/.."
out=.lake/build/face-oracle
core=Foundations/Substitutions/Evolution/FaceOracle
mkdir -p "$out" .lake/build/bin ".lake/build/lib/lean/$(dirname "$core")"
timeout 60 lake env lean -DautoImplicit=false -o ".lake/build/lib/lean/$core.olean" -c "$out/core.c" "$core.lean"
timeout 60 lake env lean -DautoImplicit=false -o ".lake/build/lib/lean/${core}Proof.olean" "${core}Proof.lean"
source scripts/face_places.sh
timeout 60 lake env lean -DautoImplicit=false -o ".lake/build/lib/lean/${core%Oracle}Tate.olean" -c "$out/tate.c" "${core%Oracle}Tate.lean"
timeout 60 lake env lean -DautoImplicit=false Implementation/Substitutions/OracleRealization.lean
timeout 60 lake env lean -DautoImplicit=false -o ".lake/build/lib/lean/${core%Oracle}Trace.olean" -c "$out/trace.c" "${core%Oracle}Trace.lean"
timeout 60 lake env lean -DautoImplicit=false -o ".lake/build/lib/lean/${core%Oracle}Pulse.olean" -c "$out/pulse.c" "${core%Oracle}Pulse.lean"
timeout 60 lake env lean -DautoImplicit=false -c "$out/main.c" Implementation/Substitutions/FaceOracleMain.lean
lake env leanc -O3 -o "$out/face-oracle" "$out/core.c" "$out/trace.c" "$out/tate.c" "$out/pulse.c" "$out/main.c" "$out/places.o" "$lib" -lgmp -lm "/usr/lib/$arch/libc.so.6" -Wl,--allow-shlib-undefined
mv "$out/face-oracle" .lake/build/bin/face-oracle
echo .lake/build/bin/face-oracle
