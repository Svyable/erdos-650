"""Test the untrusted family compressor on adversarial and random covers."""
import importlib.util
from itertools import combinations
from pathlib import Path
import random

spec = importlib.util.spec_from_file_location("f3_split", Path(__file__).with_name("split.py"))
split = importlib.util.module_from_spec(spec)
spec.loader.exec_module(split)

def require(b):
    if not b:
        raise ValueError("family shadow invariant failed")

# Equal-sized but different sets must survive separately.
cases = [[(0,1), (0,2)], [(0,), (0,1), (1,), (0,1,2), ()], [(), ()], []]
rng = random.Random(650)
for _ in range(1000):
    cases.append([tuple(i for i in range(12) if rng.randrange(2))
                  for _ in range(rng.randrange(32))])

for old in cases:
    kept, redirect = split.maximal_families(old)
    require(all(x in old for x in kept))
    require(all(set(x) <= set(kept[j]) for x, j in zip(old, redirect, strict=True)))
    require(not any(set(x) <= set(y) or set(y) <= set(x) for x, y in combinations(kept, 2)))
    raw = [7, len(old)] + [v for x in old for v in (len(x), *x)]
    emitted, families = split.famify(raw, compress=True)
    require(emitted[:2] == [7, len(emitted)-2] and len(emitted)-2 <= len(old))
    require(set().union(*(set(x) for x in old))
            <= set().union(*(set(families[k]) for k in emitted[2:])))

print(f"{len(cases)} checked replacements; noncontaining equal-size sets remain distinct")
