#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
math=$(cd "${F3_MATHLIB:?set F3_MATHLIB to the pinned mathlib checkout with cache}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object ../f3-twelve-extrema/Extremal.lean)" = 1f546b9e66a5b94ed17481e04ce0dda01657d147
test "$(git hash-object ../f3-twelve-actual/Regular.lean)" = 08a597e5db24f7fc0a7309227dad8ec5adb53e8c
test "$(git hash-object ../f3-triangles/F3Nine.lean)" = 8ae20a0b88ba7bc355e1476348bf401e2e2db5e9
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp lean-toolchain *.lean ../f3-twelve-extrema/Extremal.lean ../f3-twelve-actual/Regular.lean "$tmp/"
sed 's/^import Mathlib\.Tactic$/import Imports/' ../f3-triangles/F3Nine.lean > "$tmp/F3Nine.lean"
cd "$tmp"
lean --version | tee version
grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' version
export LEAN_PATH="$tmp:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
if grep -En '\b(sorry|admit|native_decide|axiom|constant|unsafe)\b' -- *.lean; then exit 1; fi
for m in Imports F3Nine Extremal Regular StrictCut AllWindows F3Twelve; do
  echo "Checking $m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
done
python3 - <<'PY'
import pathlib, re
allowed = {"propext", "Classical.choice", "Quot.sound"}
counts = dict(Imports=0,F3Nine=9,Extremal=17,Regular=8,StrictCut=5,AllWindows=4,F3Twelve=4)
for mod, count in counts.items():
    lines = pathlib.Path(mod + ".log").read_text().splitlines()
    if len(lines) != count:
        raise SystemExit(f"{mod} expected {count} reports")
    for line in lines:
        match = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]+)\]", line)
        if not match or not set(match[1].split(", ")) <= allowed:
            raise SystemExit(line)
print("PASS", sum(counts.values()), "axiom reports")
PY
python3 "$root/check.py" > normal
python3 -O "$root/check.py" > optimized
diff -u normal optimized
cat normal
