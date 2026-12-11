#!/usr/bin/env bash
# Build only the Pisot proof: the exact import closure of PisotTheorem, as a
# separate Lake package that contains nothing else.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/.." && pwd)
targets=(Foundations.Substitutions.Dynamics.PisotTheorem)
audit="PisotAudit.lean"
out=
packages=
recorded="$here/pisot_closure.txt"
name=pisot-monolith
update=0
build=1
kernel=root

usage() {
  cat <<'U'
usage: scripts/pisot_monolith.sh [options]
  --out DIR        where to write the bundle (default .lake/pisot-monolith)
  --packages DIR   use an existing cache of the pinned packages instead of fetching it
  --no-build       only compute the closure and write the bundle
  --kernel MODE    leanchecker on: root (default), all (every project module), none
  --followup       build the follow-up theorems instead (default .lake/pisot-followup)
  --mcroberts-rust  the original route with the S-adic extension (default .lake/mcroberts-rust)
  --best-peres-rust the follow-up route with the S-adic extension (default .lake/best-peres-rust)
  --update         rewrite the recorded closure list
U
}

while [ $# -gt 0 ]; do
  case "$1" in
    --out) out=$2; shift 2 ;;
    --packages) packages=$(cd "$2" && pwd); shift 2 ;;
    --no-build) build=0; shift ;;
    --kernel) kernel=$2; shift 2 ;;
    --update) update=1; shift ;;
    --followup)
      targets=(Foundations.Substitutions.Dynamics.PisotTheorem Foundations.Substitutions.Model.PisotAbsorption Foundations.Substitutions.Model.NativeMass)
      audit="PisotFollowupAudit.lean"
      recorded="$here/pisot_followup_closure.txt"
      name=pisot-followup
      shift ;;
    --mcroberts-rust)
      targets=(Foundations.Substitutions.Dynamics.PisotTheorem Foundations.Substitutions.Dynamics.SadicNoTrapPC)
      audit="McRobertsRustAudit.lean"
      recorded="$here/mcroberts_rust_closure.txt"
      name=mcroberts-rust
      shift ;;
    --best-peres-rust)
      targets=(Foundations.Substitutions.Dynamics.PisotTheorem Foundations.Substitutions.Model.PisotAbsorption Foundations.Substitutions.Model.NativeMass Foundations.Substitutions.Dynamics.SadicNoTrapPC)
      audit="BestPeresRustAudit.lean"
      recorded="$here/best_peres_rust_closure.txt"
      name=best-peres-rust
      shift ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done
case "$kernel" in root|all|none) ;; *) usage >&2; exit 2 ;; esac

if [ -z "$out" ]; then out="$root/.lake/$name"; fi
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$root"

# 1. The closure, read from the import headers. Computed twice: it must not vary.
lean --run "$here/ImportClosure.lean" "$root" "${targets[@]}" > "$out/closure.txt" 2> "$out/external.txt"
lean --run "$here/ImportClosure.lean" "$root" "${targets[@]}" > "$out/closure.again" 2> "$out/external.again"
cmp "$out/closure.txt" "$out/closure.again"
cmp "$out/external.txt" "$out/external.again"
rm -f "$out/closure.again" "$out/external.again"
if grep -vE '^external (Mathlib|Init|Lean|Std)(\.|$)' "$out/external.txt"; then
  echo "unexpected external import" >&2
  exit 1
fi
if [ "$update" = 1 ]; then cp "$out/closure.txt" "$recorded"; fi
if ! diff "$recorded" "$out/closure.txt"; then
  echo "closure differs from scripts/$(basename "$recorded") (rerun with --update if intended)" >&2
  exit 1
fi
count=$(wc -l < "$out/closure.txt")
echo "closure: $count project modules, dependencies first"

# 2. The bundle: the closure, one entry file, and the pinned toolchain and packages.
bundle="$out/bundle"
rm -rf "${bundle:?}/Foundations" "${bundle:?}/PisotProof.lean" "${bundle:?}/Audit.lean" "${bundle:?}/.lake/build"
mkdir -p "$bundle"
while read -r module; do
  file=${module//.//}.lean
  mkdir -p "$bundle/$(dirname "$file")"
  cp "$root/$file" "$bundle/$file"
done < "$out/closure.txt"
cp "$root/lean-toolchain" "$root/lake-manifest.json" "$bundle/"
cp "$out/closure.txt" "$bundle/closure.txt"
printf 'import %s\n' "${targets[@]}" > "$bundle/PisotProof.lean"
{
  echo 'name = "RavelLeanLib"'
  echo 'version = "0.1.0"'
  echo 'defaultTargets = ["PisotProof", "Foundations"]'
  echo
  echo '[leanOptions]'
  echo 'autoImplicit = false'
  echo
  sed -n '/^\[\[require\]\]/,/^rev/p' "$root/lakefile.toml"
  echo
  echo '[[lean_lib]]'
  echo 'name = "PisotProof"'
  echo
  echo '[[lean_lib]]'
  echo 'name = "Foundations"'
  printf 'globs = ['
  sep=
  while read -r module; do printf '%s"%s"' "$sep" "$module"; sep=', '; done < "$out/closure.txt"
  echo ']'
} > "$bundle/lakefile.toml"
cp "$here/$audit" "$bundle/Audit.lean"
(cd "$bundle" && find . -name '*.lean' -not -path './.lake/*' | LC_ALL=C sort | xargs sha256sum) > "$out/sources.sha256"
echo "bundle: $bundle"
if [ "$build" = 0 ]; then exit 0; fi

# 3. Build it.
cd "$bundle"
mkdir -p .lake
if [ -n "$packages" ]; then
  rm -f .lake/packages
  ln -s "$packages" .lake/packages
else
  lake exe cache get
fi
lake build 2>&1 | tee "$out/build.log" | grep -E '^error|✖|Build completed' || true
grep -q 'Build completed successfully' "$out/build.log"
if grep -q "declaration uses" "$out/build.log"; then echo "a declaration uses sorry" >&2; exit 1; fi

# 4. Exactly the closure was compiled as project source.
find .lake/build/lib/lean -name '*.olean' | sed -e 's#^\.lake/build/lib/lean/##' -e 's#\.olean$##' -e 's#/#.#g' | LC_ALL=C sort > "$out/compiled.txt"
{ cat "$out/closure.txt"; echo PisotProof; } | LC_ALL=C sort > "$out/expected.txt"
diff "$out/expected.txt" "$out/compiled.txt"
echo "compiled project modules: exactly the closure and PisotProof"

# 5. The statements and their axioms.
lake env lean Audit.lean | tee "$out/axioms.txt"
allowed='depends on axioms: \[propext, *Classical\.choice, *Quot\.sound\]'
found=$(tr -s '\n ' ' ' < "$out/axioms.txt" | grep -o "$allowed" | wc -l)
[ "$found" = "$(grep -c '^#print axioms' Audit.lean)" ]

# 6. Replay in the independent kernel checker.
case "$kernel" in
  none) ;;
  root)
    for module in "${targets[@]}"; do
      lake env leanchecker "$module"
      echo "leanchecker: $module"
    done ;;
  all)
    while read -r module; do
      lake env leanchecker "$module"
      echo "leanchecker: $module"
    done < "$out/closure.txt" ;;
esac
echo "done"
