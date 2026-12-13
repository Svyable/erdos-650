#!/usr/bin/env bash
# Exact-head replay: pinned Mathlib, strict Lean build, axiom audit,
# checker in normal and -O modes.  No sorry allowed in the Lean core.
set -euo pipefail
: "${F3_DILATION_MATHLIB:?Set F3_DILATION_MATHLIB to the pinned Mathlib checkout}"
mathlib_pin=065356127b1dc0016f66b7283ce0ce2c4055aa55
test "$(git -C "$F3_DILATION_MATHLIB" rev-parse HEAD)" = "$mathlib_pin"
test "$(cat "$F3_DILATION_MATHLIB/lean-toolchain")" = "leanprover/lean4:v4.35.0-rc2"
proof_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
packet="$proof_root/research/f3-dilation-padding"
if grep -n "sorry" "$packet/DilationPadding.lean" ; then
  echo "sorry found in Lean core" >&2
  exit 1
fi
cp "$packet/DilationPadding.lean" "$F3_DILATION_MATHLIB/DilationPadding.lean"
cd "$F3_DILATION_MATHLIB"
lake env lean -DwarningAsError=true \
  -o .lake/build/lib/lean/DilationPadding.olean \
  DilationPadding.lean | tee DilationPadding.audit.log
python3 "$packet/audit_axioms.py" DilationPadding.audit.log
python3 "$packet/check_dilation.py"
python3 -O "$packet/check_dilation.py"
echo "F3_DILATION_PADDING_EXIT=0"
