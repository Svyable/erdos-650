#!/usr/bin/env python3
"""Write shards.json, the fixed shard manifest for the manual fan-out.

The weights are placeholders (vertex count squared, the table cost) until the
benchmark of easy, typical and hard 16-label profiles gives measured per-profile
costs; pass --costs FILE (lines "name seconds") to use measured ones.
`enabled` stays false until the colouring bound is proved and timed.
usage: manifest.py [--shards K] [--costs FILE] > shards.json
"""
import argparse, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from coverage import required, name

def vertices(n, L, H, s):
    c = 0
    for i in range(L):
        for u in range(L, H):
            if s and u == H - 1: continue
            for j in range(H, n):
                c += 1
                for v in range(u + 1, H):
                    c += 1
                    if i > 0 and j + 1 < n: c += v - u - 1
    return c

ap = argparse.ArgumentParser()
ap.add_argument('--shards', type=int, default=20)
ap.add_argument('--costs')
a = ap.parse_args()
cost = {}
if a.costs:
    for line in open(a.costs):
        k, v = line.split()[:2]; cost[k] = float(v)
profs = required()
w = {name(*t): cost.get(name(*t), vertices(*t) ** 2) for t in profs}
shards = [[] for _ in range(a.shards)]; load = [0.0] * a.shards
for t in sorted(profs, key=lambda t: -w[name(*t)]):
    k = min(range(a.shards), key=lambda i: load[i])
    shards[k].append(list(t)); load[k] += w[name(*t)]
doc = {'enabled': False,
       'weights': 'measured' if a.costs else 'placeholder: vertices squared',
       'required': [list(t) for t in profs],
       'shards': [{'id': f's{i:02d}', 'profiles': sorted(sh)} for i, sh in enumerate(shards)]}
# one profile per line keeps diffs of the manifest readable
txt = json.dumps(doc, indent=1)
import re
txt = re.sub(r'\[\s+(\d+),\s+(\d+),\s+(\d+),\s+(\d+)\s+\]', r'[\1, \2, \3, \4]', txt)
print(txt)
