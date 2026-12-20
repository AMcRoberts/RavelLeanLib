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
python3 - "$backend/places.gp" > "$out/places.inc" <<'PY'
import json,sys
print("static const char *program[] = {")
lines=[]
for line in open(sys.argv[1]):
    line=line.strip()
    if not line or line.startswith(chr(92)):continue
    lines.append(line)
    if line=='}' or (len(lines)==1 and not line.endswith('{')):
        print(json.dumps(' '.join(lines).replace('{','').replace('}',''))+',')
        lines=[]
assert not lines
print("NULL};")
PY
gcc -O2 -fPIC -I"$out" -I"$(lean --print-prefix)/include" -I"$pari/include/$arch" -I"$pari/include" -c "$backend/places.c" -o "$out/places.o"
