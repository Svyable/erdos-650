#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
src=research/f3-fourteen-chain-packet
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT

# Exact computational replay (C enumerator + stdlib rational checker).
cc -O3 -o "$w/genchain" "$src/genchain.c"
GENCHAIN="$w/genchain" python3 "$src/replay.py" > "$w/normal"
GENCHAIN="$w/genchain" python3 -O "$src/replay.py" > "$w/optimized"
diff -u "$w/normal" "$w/optimized"
cat "$w/normal"

# Lean finite core on the pinned toolchain.
m=$(cd "${F3_MATHLIB:?set F3_MATHLIB to pinned Mathlib checkout with cache}" && pwd)
test "$(git -C "$m" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
pin=leanprover/lean4:v4.33.1
cp "$src/ChainPacketCore.lean" "$w/"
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
    ChainPacketCore.lean; then
  exit 1
fi
lean -DwarningAsError=true -o ChainPacketCore.olean ChainPacketCore.lean \
  2>&1 | tee ChainPacketCore.log
python3 - <<'PY'
import pathlib, re
s = pathlib.Path("ChainPacketCore.log").read_text()
rows = re.findall(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    s)
wanted = {"farkas_sound", "two_missing_of_disjoint_pairs",
          "all_farkas_patterns_valid"}
if {a.split(".")[-1] for a, _ in rows} != wanted or len(rows) != len(wanted):
    raise SystemExit(("axiom audit entries", rows))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in rows:
    if not {a.strip() for a in ax.split(",") if a.strip()} <= allowed:
        raise SystemExit(("nonstandard axiom", name, ax))
print("ChainPacketCore", len(rows), "STANDARD_ONLY")
PY
echo CHAIN_PACKET_EXIT=0
