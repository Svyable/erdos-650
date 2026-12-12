#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
: "${F3_ELEVEN_MATHLIB:?Set pinned Mathlib checkout}"
test "$(git -C "$F3_ELEVEN_MATHLIB" rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
test "$(cat "$F3_ELEVEN_MATHLIB/lean-toolchain")" = leanprover/lean4:v4.35.0-rc2
git -C "$root" rev-parse HEAD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$root/research/f3-eleven-pairs/DistinctGapTen.lean" "$d/"
cp "$root/research/f3-ap-collision/APCollision.lean" "$d/"
cd "$F3_ELEVEN_MATHLIB"
lake env lean --version
lake env bash -c '
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in DistinctGapTen APCollision; do
  if grep -nE "\\b(sorry|admit|native_decide)\\b|^[[:space:]]*(axiom|constant)[[:space:]]" "$module.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done
' bash "$d"
python3 - "$d" <<'PY'
import pathlib,re,sys
d=pathlib.Path(sys.argv[1])
allowed={"propext","Classical.choice","Quot.sound"}
expected={"full_ap_row_overlap","mem_rowsAt","rowsAt_cap","rowsAt_nonempty",
    "outputFibre_card","sum_rowsAt_card","collision_edge_iff","collision_fibres_disjoint",
    "exact_collision_identity","collision_budget","six_output_rigidity",
    "triangle_without_triple","triangle_with_triple"}
for module in ["DistinctGapTen","APCollision"]:
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                    (d/(module+".log")).read_text())
    assert rows
    if module=="APCollision":
        assert len(rows)==len(expected) and {n.split(".")[-1] for n,_ in rows}==expected
    for n,s in rows:
        assert {x.strip() for x in s.split(",") if x.strip()}<=allowed,(n,s)
    print(module,len(rows),"STANDARD_ONLY")
PY
python3 "$root/research/f3-ap-collision/check.py" > "$d/test.log"
python3 -O "$root/research/f3-ap-collision/check.py" > "$d/test-opt.log"
diff -u "$d/test.log" "$d/test-opt.log"
cat "$d/test.log"
echo AP_COLLISION_EXIT=0
