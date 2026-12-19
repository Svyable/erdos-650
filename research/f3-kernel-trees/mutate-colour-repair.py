#!/usr/bin/env python3
"""Create a negative control from a real repaired leaf; never use for a donor."""
import json
import os
from pathlib import Path
import sys

if len(sys.argv) != 3:
    sys.exit("usage: mutate-colour-repair.py GOOD/p_15_5_9_1.json BAD/p_15_5_9_1.json")
good, bad = map(Path, sys.argv[1:])
good, bad = good.resolve(), bad.resolve()
if good == bad or bad.exists() or good.name != "p_15_5_9_1.json" or bad.name != good.name:
    sys.exit("expected distinct fresh output for P15_5_9_1")
source = Path(__file__).with_name("gen.py")
src = source.read_text(encoding="utf-8")
needle = "            toks.extend([7,len(fixed)]"
if src.count(needle) != 1:
    raise RuntimeError("repair emitter changed")
# Record token offsets in memory without changing generation or the JSON format.
src = src.replace(needle, "            emitted.append((len(toks), fixed))\n" + needle)
os.environ["F3_REPAIR_COLOUR"] = "1"
sys.argv = [str(source), "15", "5", "9", "1"]
env = {"emitted": []}
exec(compile(src, str(source), "exec"), env)
j = json.loads(good.read_text(encoding="utf-8"))
if j["toks"] != env["toks"]:
    raise RuntimeError("control was not produced by the same repair run")
adj = env["sadj"]
for off, colour in env["emitted"]:
    positions = []
    j0 = off + 2
    for cl in colour:
        positions.append(list(range(j0 + 1, j0 + 1 + len(cl))))
        j0 += len(cl) + 1
    if any(j["toks"][p] != v for cl, ix in zip(colour, positions) for v, p in zip(cl, ix)):
        raise RuntimeError("token offsets do not match colours")
    for i, c in enumerate(colour):
        if len(c) < 2:
            continue
        for k, d in enumerate(colour):
            if i == k:
                continue
            for x, a in enumerate(c):
                for y, b in enumerate(d):
                    if not any(v != a and (adj[b] >> v) & 1 for v in c):
                        continue
                    a0, b0 = positions[i][x], positions[k][y]
                    j["toks"][a0], j["toks"][b0] = j["toks"][b0], j["toks"][a0]
                    bad.parent.mkdir(parents=True, exist_ok=True)
                    bad.write_text(json.dumps(j), encoding="utf-8")
                    print(f"negative control: swapped {a} and {b} at repaired tag-7 token {off}")
                    sys.exit(0)
raise RuntimeError("no edge mutation found")
