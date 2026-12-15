#!/usr/bin/env bash
set -euo pipefail
proof_root=$(git rev-parse --show-toplevel)
: "${F3_ELEVEN_MATHLIB:?Set F3_ELEVEN_MATHLIB to the pinned Mathlib checkout}"
mathlib_pin=065356127b1dc0016f66b7283ce0ce2c4055aa55
test "$(git -C "$F3_ELEVEN_MATHLIB" rev-parse HEAD)" = "$mathlib_pin"
test "$(cat "$F3_ELEVEN_MATHLIB/lean-toolchain")" = "leanprover/lean4:v4.35.0-rc2"
git -C "$proof_root" rev-parse HEAD
cp "$proof_root/research/f3-ten-gap/DistinctGap.lean" "$F3_ELEVEN_MATHLIB/DistinctGap.lean"
cp "$proof_root/research/f3-triangles/F3Nine.lean" "$F3_ELEVEN_MATHLIB/F3Nine.lean"
cp "$proof_root/research/f3-ten-endpoint/Endpoint.lean" "$F3_ELEVEN_MATHLIB/Endpoint.lean"
cp "$proof_root/research/f3-ten-endpoint/F3Ten.lean" "$F3_ELEVEN_MATHLIB/F3TenEndpoint.lean"
for module in DistinctGapTen MissingPairs ElevenCapacity F3Eleven; do
  cp "$proof_root/research/f3-eleven-pairs/$module.lean" "$F3_ELEVEN_MATHLIB/$module.lean"
done
cd "$F3_ELEVEN_MATHLIB"
python3 - <<'PY'
import re
from pathlib import Path
for name in ("DistinctGap","F3Nine","Endpoint","F3TenEndpoint","DistinctGapTen","MissingPairs","ElevenCapacity","F3Eleven"):
    text=Path(name+".lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s",text,re.M):
        raise SystemExit(("forbidden source token",name))
PY
lake env lean --version
for module in DistinctGap F3Nine Endpoint F3TenEndpoint; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$module.olean" "$module.lean" | tee "$module.audit.log"
done
set +e
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/DistinctGapTen.olean DistinctGapTen.lean | tee DistinctGapTen.audit.log
cap_status=${PIPESTATUS[0]}
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/MissingPairs.olean MissingPairs.lean | tee MissingPairs.audit.log
missing_status=${PIPESTATUS[0]}
capacity_status=1
final_status=1
if [[ "$missing_status" = 0 ]]; then
  lake env lean -DwarningAsError=true -o .lake/build/lib/lean/ElevenCapacity.olean ElevenCapacity.lean | tee ElevenCapacity.audit.log
  capacity_status=${PIPESTATUS[0]}
fi
if [[ "$cap_status" = 0 && "$capacity_status" = 0 ]]; then
  lake env lean -DwarningAsError=true -o .lake/build/lib/lean/F3Eleven.olean F3Eleven.lean | tee F3Eleven.audit.log
  final_status=${PIPESTATUS[0]}
fi
set -e
test "$cap_status" = 0
test "$missing_status" = 0
test "$capacity_status" = 0
test "$final_status" = 0
python3 "$proof_root/research/f3-eleven-pairs/audit.py" "$F3_ELEVEN_MATHLIB"
python3 "$proof_root/research/f3-eleven-pairs/check_eleven.py" | tee eleven-python.log
python3 -O "$proof_root/research/f3-eleven-pairs/check_eleven.py" | tee eleven-python-opt.log
diff -u eleven-python.log eleven-python-opt.log
echo "F3_ELEVEN_PAIRS_EXIT=0"
