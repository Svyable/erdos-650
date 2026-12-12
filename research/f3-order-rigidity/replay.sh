#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
: "${F3_ELEVEN_MATHLIB:?Set pinned Mathlib checkout}"
test "$(git -C "$F3_ELEVEN_MATHLIB" rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
test "$(cat "$F3_ELEVEN_MATHLIB/lean-toolchain")" = leanprover/lean4:v4.35.0-rc2
git -C "$root" rev-parse HEAD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$root/research/f3-ten-gap/DistinctGap.lean" "$d/"
cp "$root/research/f3-triangles/F3Nine.lean" "$d/"
cp "$root/research/f3-ten-endpoint/Endpoint.lean" "$d/"
cp "$root/research/f3-ten-endpoint/F3Ten.lean" "$d/F3TenEndpoint.lean"
cp "$root/research/f3-crossed-row/"{CrossedRow,ActualBridge}.lean "$d/"
cp "$root/research/f3-order-rigidity/"{OrderRigidity,OrderAdapter}.lean "$d/"
cd "$F3_ELEVEN_MATHLIB"
lake env lean --version
lake env bash -c '
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in DistinctGap F3Nine Endpoint F3TenEndpoint CrossedRow ActualBridge OrderRigidity OrderAdapter; do
  if grep -nE "\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]" "$module.lean"; then exit 1; fi
  lean -o "$module.olean" "$module.lean" | tee "$module.log"
done
' bash "$d"
python3 - "$d" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
allowed={"propext","Classical.choice","Quot.sound"}
expected={"OrderRigidity":10,"OrderAdapter":5}
for m in ["DistinctGap","F3Nine","Endpoint","F3TenEndpoint","CrossedRow","ActualBridge",*expected]:
    logs=(p/(m+".log")).read_text()
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",logs)
    assert rows and (m not in expected or len(rows)==expected[m]), (m,len(rows))
    for name,s in rows:
        assert {x.strip() for x in s.split(",") if x.strip()}<=allowed, (name,s)
    print(m,len(rows),"STANDARD_ONLY")
PY
sha256sum "$root/research/f3-order-rigidity/check.py"
python3 "$root/research/f3-order-rigidity/check.py" > "$d/test.log"
python3 -O "$root/research/f3-order-rigidity/check.py" > "$d/test-opt.log"
diff -u "$d/test.log" "$d/test-opt.log"
cat "$d/test.log"
echo ORDER_RIGIDITY_EXIT=0
