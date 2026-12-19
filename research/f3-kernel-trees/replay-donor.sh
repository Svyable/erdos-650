#!/usr/bin/env bash
# replay-donor.sh TOOLS BASE WORK RAWJSON OUTTAR
#
# Kernel-replay one 16-label donor tree on prebuilt checker oleans and pack
# its module directory. TOOLS is a checkout of the donor tools (#131 head),
# BASE the shared checker workspace from `check.sh --base` with its
# SHA256SUMS-olean.txt, RAWJSON the raw tree p_15_L_H_s.json.
#
# split-limits.py first rewrites how split.py writes `subs` and `pieces`
# (in chunks), so donors with thousands of subtrees elaborate. Resource
# limits only: the kernel checks every declaration, and audit.py still
# requires standard axioms.
set -euo pipefail
tools=$1 base=$2 work=$3 raw=$4 out=$5
: "${F3_MATHLIB:?F3_MATHLIB must point at the pinned Mathlib checkout}"
name=$(basename "$raw" .json); donor="P${name#p_}"

python3 -I "$(dirname "$0")/split-limits.py" "$tools/research/f3-kernel-trees/split.py"
git -C "$tools" diff --stat

F3_WORK="$work" F3_BASE="$base" \
  F3_JOBS=${F3_JOBS:-2} TABLE_ROWS=24 F3_FAMILY_ROWS=128 F3_FAMILY_SHADOW=1 CH=350 G=4 \
  bash "$tools/research/f3-kernel-trees/check.sh" "$raw"
test -s "$work/$donor/All.olean"
python3 -I "$tools/research/f3-kernel-trees/audit.py" "$work" "$donor.closed"
# the donor compiled against exactly the shared checker oleans
(cd "$work" && sha256sum --strict -c --ignore-missing "$base/SHA256SUMS-olean.txt")
tar -C "$work" -I 'zstd -T0 -3' -cf "$out" "$donor"
echo "packed $donor -> $out"
