#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
: "${F3_MATHLIB:?Set pinned Mathlib checkout}"
test "$(git -C "$F3_MATHLIB" rev-parse HEAD)" = 065356127b1dc0016f66b7283ce0ce2c4055aa55
test "$(cat "$F3_MATHLIB/lean-toolchain")" = leanprover/lean4:v4.35.0-rc2
git -C "$root" rev-parse HEAD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$root/research/f3-twelve-extrema/Extremal.lean" "$root/research/f3-twelve-actual/Regular.lean" "$root/research/f3-thirteen-defect/DefectConcentration.lean" "$d/"
cd "$F3_MATHLIB"
lake env lean --version
lake env bash -c '
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Extremal Regular DefectConcentration; do
  if grep -nE "\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]" "$module.lean"; then exit 1; fi
  lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done
' bash "$d"
python3 - "$d" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
allowed={"propext","Classical.choice","Quot.sound"}
for module in ("Extremal","Regular","DefectConcentration"):
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",(p/(module+".log")).read_text())
    if not rows or (module=="DefectConcentration" and len(rows)!=19):
        raise SystemExit(("audit count",module,len(rows)))
    for name,s in rows:
        if not {x.strip() for x in s.split(",") if x.strip()}<=allowed:
            raise SystemExit(("nonstandard axiom",name,s))
    print(module,len(rows),"STANDARD_ONLY")
PY
python3 "$root/research/f3-thirteen-defect/check.py" > "$d/test.log"
python3 -O "$root/research/f3-thirteen-defect/check.py" > "$d/test-opt.log"
diff -u "$d/test.log" "$d/test-opt.log"
cat "$d/test.log"
echo DEFECT_EXIT=0
