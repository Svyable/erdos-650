#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
src=research/f3-fourteen-middle3
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT

# Exact computational replay (C enumerator + stdlib integer checker).
cc -O3 -o "$w/gen3" "$src/gen3.c"
GEN3="$w/gen3" python3 "$src/replay.py" > "$w/normal"
GEN3="$w/gen3" python3 -O "$src/replay.py" > "$w/optimized"
diff -u "$w/normal" "$w/optimized"
cat "$w/normal"

# Lean finite core on the pinned toolchain.
m=$(cd "${F3_MATHLIB:?set F3_MATHLIB to pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$m" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
pin=leanprover/lean4:v4.33.1
cp "$src/MiddleThreeCore.lean" "$w/"
mkdir -p "$w/patterns"
cp "$src"/patterns/Patterns*.lean "$w/patterns/"
cd "$w"
export LEAN_PATH="$w:$m/.lake/build/lib/lean"
for l in "$m"/.lake/packages/*/.lake/build/lib/lean; do
  export LEAN_PATH="$LEAN_PATH:$l"
done
lean() {
  if [[ -n "${F3_LEAN:-}" ]]; then "$F3_LEAN" "$@"; else elan run "$pin" lean "$@"; fi
}
lean --version | grep -F 'version 4.33.1'
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' \
    MiddleThreeCore.lean patterns/Patterns*.lean; then
  exit 1
fi
lean -DwarningAsError=true -o MiddleThreeCore.olean MiddleThreeCore.lean \
  2>&1 | tee MiddleThreeCore.log
python3 - <<'PY'
import pathlib, re
s = pathlib.Path("MiddleThreeCore.log").read_text()
rows = re.findall(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    s)
wanted = {"farkas_sound", "rectangle_missing_ge_nine",
          "rectangle_missing_ge_eight", "gap_patterns_valid"}
if {a.split(".")[-1] for a, _ in rows} != wanted or len(rows) != len(wanted):
    raise SystemExit(("axiom audit entries", rows))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in rows:
    if not {a.strip() for a in ax.split(",") if a.strip()} <= allowed:
        raise SystemExit(("nonstandard axiom", name, ax))
print("MiddleThreeCore", len(rows), "STANDARD_ONLY")
PY
for f in patterns/Patterns*.lean; do
  base=$(basename "$f" .lean)
  lean -DwarningAsError=true -o "$base.olean" "$f" 2>&1 | tee "$base.log"
  python3 - "$base" <<'PYEOF'
import pathlib, re, sys
base = sys.argv[1]
s = pathlib.Path(base + ".log").read_text()
rows = re.findall(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    s)
if len(rows) != 1 or not rows[0][0].endswith("all_farkas_patterns_valid" + base[-2:]):
    raise SystemExit(("chunk axiom audit", base, rows))
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not {a.strip() for a in rows[0][1].split(",") if a.strip()} <= allowed:
    raise SystemExit(("nonstandard axiom", base, rows))
print(base, "STANDARD_ONLY")
PYEOF
done
echo MIDDLE3_EXIT=0
