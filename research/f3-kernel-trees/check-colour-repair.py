#!/usr/bin/env python3
"""Exercise the ordinary colour-leaf generator under python -I -O."""
import ast
from itertools import combinations
from pathlib import Path

path = Path(__file__).with_name("gen.py")
syntax = ast.parse(path.read_text(encoding="utf-8"))
fn = [node for node in syntax.body
      if isinstance(node, ast.FunctionDef) and node.name == "repair_colour"]
if len(fn) != 1:
    raise RuntimeError("expected one colour repair definition")
env = {}
exec(compile(ast.Module(body=fn, type_ignores=[]), str(path), "exec"), env)
repair = env["repair_colour"]


def valid(groups, adj, vertices):
    return (sorted(v for g in groups for v in g) == vertices
            and all(g and all(not adj[v] >> w & 1 for v, w in combinations(g, 2))
                    for g in groups))


checked = used = 0
for n in range(1, 7):
    vs = list(range(n))
    edges = list(combinations(vs, 2))
    for bits in range(1 << len(edges)):
        adj = [0] * n
        for i, (v, w) in enumerate(edges):
            if bits >> i & 1:
                adj[v] |= 1 << w
                adj[w] |= 1 << v
        for order in (vs, vs[::-1]):
            groups = []
            for v in order:
                for g in groups:
                    if all(not adj[v] >> w & 1 for w in g):
                        g.append(v)
                        break
                else:
                    groups.append([v])
            out = repair(groups, adj)
            checked += 1
            if out is not None:
                if len(out) != len(groups)-1 or not valid(out, adj, vs):
                    raise RuntimeError(("invalid repair", edges, bits, order, out))
                used += 1

# Greedy low-rank order miscolours a four-vertex path (edges 0-1, 0-3, 1-2).
adj = [10, 5, 2, 1]
if repair([[0, 2], [1, 3]], adj) is not None:
    raise RuntimeError("a path with an edge cannot use just one colour")
if not valid([[0, 2], [1, 3]], adj, list(range(4))):
    raise RuntimeError("expected the two-colour path partition")
if valid([[0, 1], [2, 3]], adj, list(range(4))):
    raise RuntimeError("edge mutation accepted")
if not used:
    raise RuntimeError("test never saw a repair")
print(f"COLOUR_REPAIR_PASS {checked} checks; {used} valid repairs")
