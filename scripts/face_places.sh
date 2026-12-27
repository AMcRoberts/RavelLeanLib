# Sourced by build_face_oracle.sh in the project root.
backend=Implementation/Substitutions/Adelic
pari="${PARI_PREFIX:-/usr}"
arch=$(gcc -print-multiarch)
if [[ ! -f "$pari/include/$arch/pari/pari.h" && -f "$out/pari/usr/include/$arch/pari/pari.h" ]]; then
  pari="$out/pari/usr"
fi
lib="$pari/lib/$arch/libpari.a"
if [[ ! -f "$lib" ]]; then lib="$pari/lib/libpari.a"; fi
if [[ ! -f "$lib" ]]; then
  echo 'Install libpari-dev or set PARI_PREFIX to an extracted PARI installation.' >&2
  exit 1
fi
awk -f "$backend/embed.awk" "$backend/scalar.gp" "$backend/places.gp" > "$out/places.inc"
gcc -O2 -fPIC -I"$out" -I"$(lean --print-prefix)/include" -I"$pari/include/$arch" -I"$pari/include" -c "$backend/places.c" -o "$out/places.o"
