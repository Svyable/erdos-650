#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root/research/f3-twelve-complete"
math=$(cd "$F3_MATHLIB" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object ../f3-twelve-extrema/Extremal.lean)" = 1f546b9e66a5b94ed17481e04ce0dda01657d147
test "$(git hash-object ../f3-twelve-actual/Regular.lean)" = 08a597e5db24f7fc0a7309227dad8ec5adb53e8c
test "$(git hash-object ../f3-triangles/F3Nine.lean)" = 8ae20a0b88ba7bc355e1476348bf401e2e2db5e9
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp lean-toolchain *.lean ../f3-twelve-extrema/Extremal.lean ../f3-twelve-actual/Regular.lean "$tmp/"
cp "$root/research/f3-thirteen-middle/"*.lean "$tmp/"
sed 's/^import Mathlib\.Tactic$/import Imports/' ../f3-triangles/F3Nine.lean > "$tmp/F3Nine.lean"
cd "$tmp"
lean --version | tee version
grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' version
export LEAN_PATH="$tmp:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
if grep -En '\b(sorry|admit|native_decide|axiom|constant|unsafe)\b' -- *.lean; then exit 1; fi
for m in Imports F3Nine Extremal Regular StrictCut AllWindows F3Twelve RegularNearSaturation MiddleTransport RowKinds AlignedClosure; do
  echo "Checking $m"
  lean -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
done
python3 - <<'PY'
import pathlib,re
allowed={"propext","Classical.choice","Quot.sound"}
counts=dict(Imports=0,F3Nine=9,Extremal=17,Regular=8,StrictCut=5,AllWindows=4,F3Twelve=4,RegularNearSaturation=7,MiddleTransport=14,RowKinds=6,AlignedClosure=3)
for m,count in counts.items():
    s=pathlib.Path(m+".log").read_text()
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    assert len(rows)==count,(m,len(rows),count)
    for name,ax in rows:
        assert {x.strip() for x in ax.split(",") if x.strip()}<=allowed,(name,ax)
    print(m,count,"STANDARD_ONLY")
PY
sha256sum "$root/research/f3-thirteen-middle/check.py"
python3 "$root/research/f3-thirteen-middle/check.py" > normal
python3 -O "$root/research/f3-thirteen-middle/check.py" > optimized
diff -u normal optimized
cat normal
echo MIDDLE_TRANSPORT_EXIT=0
