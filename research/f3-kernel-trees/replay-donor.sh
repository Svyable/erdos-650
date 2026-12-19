#!/usr/bin/env bash
# replay-donor.sh TOOLS BASE WORK RAWJSON OUTTAR
#
# Kernel-replay one 16-label donor tree on prebuilt checker oleans and pack
# its module directory. TOOLS is a checkout of the donor tools (#131 head),
# BASE the shared checker workspace from `check.sh --base` with its
# SHA256SUMS-olean.txt, RAWJSON the raw tree p_15_L_H_s.json.
#
# Two elaboration limits are handled before splitting:
#  - the dispatcher theorem `pieces` gets maxHeartbeats 8000000;
#  - `subs` (one entry per subtree) is written as chunks of at most
#    SUBS_CHUNK entries, `subs := subs0 ++ subs1 ++ ...`, each chunk with
#    maxHeartbeats 8000000. One literal with 2206 entries (P15_4_12_1) ran out
#    of the default 200000 heartbeats, and one with about 20500 (P15_4_11_0)
#    hit maxRecDepth even at 100000. `subs` denotes the same list either way,
#    `subs_len` is still checked by the kernel, and audit.py still requires
#    standard axioms. These are resource limits only.
set -euo pipefail
tools=$1 base=$2 work=$3 raw=$4 out=$5
: "${F3_MATHLIB:?F3_MATHLIB must point at the pinned Mathlib checkout}"
name=$(basename "$raw" .json); donor="P${name#p_}"

python3 -I - "$tools/research/f3-kernel-trees/split.py" "${SUBS_CHUNK:-500}" <<'PY'
import sys
from pathlib import Path
p = Path(sys.argv[1]); s = p.read_text()
CHUNK = int(sys.argv[2])
SUBS_CHUNKS = f"""SUBS_CHUNK = {CHUNK}
def subs_chunks(subs):
    ent = [f'⟨[{{",".join(blk(b) for b in P)}}],{{C}}⟩' for P, C in subs]
    parts = [ent[i:i + SUBS_CHUNK] for i in range(0, len(ent), SUBS_CHUNK)] or [[]]
    out = ''.join('set_option maxHeartbeats 8000000 in\\n'
                  f'def subs{{k}} : List St := [' + ',\\n  '.join(c) + ']\\n'
                  for k, c in enumerate(parts))
    return out + 'def subs : List St := ' + ' ++ '.join(f'subs{{k}}' for k in range(len(parts))) + '\\n'

"""
for old, new in [
    ("f'theorem pieces :", r"f'set_option maxHeartbeats 8000000 in\ntheorem pieces :"),
    ("""        'def subs : List St := [' + ',\\n  '.join(f'⟨[{",".join(blk(b) for b in P)}],{C}⟩' for P,C in subs) + ']\\n'\n""",
     """        + subs_chunks(subs) +\n"""),
    ("def main(path, outroot):\n", SUBS_CHUNKS + "def main(path, outroot):\n"),
]:
    if new in s:
        continue
    assert s.count(old) == 1, old
    s = s.replace(old, new)
p.write_text(s)
PY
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
