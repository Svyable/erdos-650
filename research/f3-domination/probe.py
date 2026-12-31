"""Read-only domination scout; this never prunes the baseline traversal.

From the repo root:
  git show 70506df:research/f3-kernel-trees/gen.py >/tmp/f3-gen.py
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 F3_FREEZE_COLOUR=1 F3_COLOUR_FIRST=1 \
    python research/f3-domination/probe.py /tmp/f3-gen.py 15 3 11 0

Observed new graph closures (out of the first 600 eligible baseline states):
  15 3 10 0: 108; 15 3 11 0: 466; 15 4 10 0: 50; 15 5 11 1: 127.
The eligibility filter is at the normal branching point, with 2..72 live
vertices. New means both baseline and freshly recomputed original colouring
fail, whereas fresh colouring after domination succeeds. This is a bounded
search sample, not an estimate of total replay savings or a Lean certificate.
"""
import sys
from pathlib import Path

INSTRUMENT = "import time\nPROBE = Counter()\nPROBE_NS = [0]\ndef probe(P, C):\n    if not 2 <= C.bit_count() <= 72: return\n    start = time.perf_counter_ns()\n    R = C\n    while R:\n        cur = R\n        found = False\n        while cur and not found:\n            ubit = cur & -cur\n            cur ^= ubit\n            nu = sadj[ubit.bit_length()-1] & R\n            options = R & ~(nu | ubit)\n            while options:\n                vbit = options & -options\n                options ^= vbit\n                if not (nu & ~sadj[vbit.bit_length()-1]):\n                    R ^= ubit\n                    found = True\n                    break\n        if not found: break\n    PROBE['samples'] += 1\n    PROBE['removed'] += C.bit_count()-R.bit_count()\n    PROBE['changed'] += int(R != C)\n    if R != C:\n        fresh = len(P)+len(colour(C)) < T\n        shrunk = len(P)+len(colour(R)) < T\n        PROBE['fresh_only'] += int(fresh)\n        PROBE['new_closures'] += int(shrunk and not fresh)\n        PROBE['fresh_regressions'] += int(fresh and not shrunk)\n    PROBE_NS[0] += time.perf_counter_ns() - start\n    if PROBE['samples'] >= 600:\n        print(\"PROBE\", dict(PROBE), \"nodes\", st['nodes'], \"probe_ms\", PROBE_NS[0]/1e6, flush=True)\n        sys.exit(0)\n\n"
TAIL = "print(\"PROBE\", dict(PROBE), \"nodes\", st['nodes'], \"probe_ms\", PROBE_NS[0]/1e6, flush=True)\n"

def main():
    if len(sys.argv) != 6:
        raise SystemExit("usage: probe.py PINNED_GEN.py n L H s")
    f = Path(sys.argv.pop(1))
    source = f.read_text()
    edits = (
        ("def visit(P,C,fresh,frozen=None,previous=None):", INSTRUMENT),
        ("    # branch on the last vertex", "    probe(P,C)\n"),
        ("if OUT:\n", TAIL),
    )
    for anchor, addition in edits:
        if source.count(anchor) != 1:
            raise SystemExit(f"Expected a unique marker in pinned generator: {anchor}")
        source = source.replace(anchor, addition + anchor, 1)
    exec(compile(source, str(f), "exec"), {"__name__": "__main__", "__file__": str(f)})

if __name__ == "__main__":
    main()
