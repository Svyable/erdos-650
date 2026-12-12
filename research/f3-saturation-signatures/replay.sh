#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
: "${F3_ELEVEN_MATHLIB:?Set pinned Mathlib checkout}"
test "$(git -C "$F3_ELEVEN_MATHLIB" rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
test "$(cat "$F3_ELEVEN_MATHLIB/lean-toolchain")" = "leanprover/lean4:v4.35.0-rc2"
git -C "$root" rev-parse HEAD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$root/research/f3-crossed-row/CrossedRow.lean" "$d/"
cp "$root/research/f3-saturation-signatures/"*.lean "$d/"
cd "$F3_ELEVEN_MATHLIB"
lake env lean --version
lake env bash -c '
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in CrossedRow Saturation Star Path SharpAP; do
  if grep -nE "\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]" "$module.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done
' bash "$d"
python3 - "$d" <<'PY'
import pathlib,re,sys
d=pathlib.Path(sys.argv[1])
expected={
"Saturation":{"saturated_extrema","three_sum_successor_impossible","three_heavy_rows_impossible"},
"Star":{"three_point_sum_successor","missing_center_star_impossible","grid_three_four_four_sharp","grid_four_four_three_sharp"},
"Path":{"minimal_path_three","full_three_ap_path"},
"SharpAP":{"ordered_three","full_ap_33","ap_eleven_sharp","sharp_eight_control","unified_twelve_gate"}}
allowed={"propext","Classical.choice","Quot.sound"}
for m in ("CrossedRow",*expected):
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",(d/(m+".log")).read_text())
    assert_count=12 if m=="CrossedRow" else len(expected[m])
    if len(rows)!=assert_count or (m in expected and {n for n,_ in rows}!={"Erdos650Saturation."+n for n in expected[m]}):
        raise SystemExit((m,"wrong audit names",rows))
    if any(not {x.strip() for x in s.split(",") if x.strip()}<=allowed for n,s in rows):
        raise SystemExit((m,"nonstandard axioms",rows))
    print(m,len(rows),"STANDARD_ONLY")
PY
python3 "$root/research/f3-saturation-signatures/check.py" >"$d/test"
python3 -O "$root/research/f3-saturation-signatures/check.py" >"$d/test-opt"
diff -u "$d/test" "$d/test-opt"
cat "$d/test"
echo F3_SATURATION_EXIT=0
