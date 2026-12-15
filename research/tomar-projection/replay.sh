#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
base="$root/research/f3-crt-counterexample"
src="$root/research/tomar-projection"
donor_sha=9b39a721f25575058605ae71e6697f53fb161cfe
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$work" init -q donor
git -C "$work/donor" remote add origin https://github.com/tejasvi/sum-difference-exponents.git
git -C "$work/donor" fetch --quiet --depth=1 origin "$donor_sha"
git -C "$work/donor" checkout --quiet --detach FETCH_HEAD
test "$(git -C "$work/donor" rev-parse HEAD)" = "$donor_sha"
cd "$work/donor/lean"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0-rc3
test "$(python3 -c 'import json; print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"]=="mathlib"))')" = c55e6e786f49471c72fbddbec5415808896aec1e
lean --version
lake exe cache get
# The immutable donor has upstream linter warnings on the pinned toolchain.
# Its source build must still exit 0. Our local modules use fatal warnings,
# and the donor theorem is in the transitive standard-axiom audit below.
lake build +EntropyBounds.GlueG.Certs.CL3B6SC.Final
if grep -En '\b(sorry|admit|native_decide|sorryAx)\b' "$src/"*.lean; then exit 1; fi
mkdir "$work/out"
lake env python3 "$src/build.py" "$base" "$src" "$work/out" | tee "$work/audit.log"
python3 - "$work/audit.log" <<'PY'
import re, sys
rows = dict(re.findall(r"^'(.*?)' depends on axioms:\s*\[([^\]]*)\]", open(sys.argv[1]).read(), re.M))
required = {
  "EntropyBounds.GlueG.Certs.CL3B6SC.set_ineq'",
  "Erdos650Three.projection_bound_of_power",
  "Erdos650Three.signed_power_of_ratio",
  "Erdos650Three.width_power_of_projection",
  "Erdos650Three.tomar_strictly_improves",
  "Erdos650Three.tomar_projection_bound",
  "Erdos650Three.tomar_signed_matching_power",
  "Erdos650Three.tomar_width_matching_power",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert required <= rows.keys(), sorted(required - rows.keys())
for name, axioms in rows.items():
    assert set(axioms.replace(",", " ").split()) <= allowed, (name, axioms)
print(f"{len(required)} required theorem audits passed; {len(rows)} audit rows scanned")
PY
