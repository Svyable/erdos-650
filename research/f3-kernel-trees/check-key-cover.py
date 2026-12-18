#!/usr/bin/env python3
"""Check the generator's pure cover helper against exhaustive small oracles."""
import ast
from pathlib import Path

g = Path(__file__).with_name("gen.py")
src = ast.parse(g.read_text())
function = next(n for n in src.body if isinstance(n, ast.FunctionDef)
                and n.name == "minimum_key_cover")
env = {}
exec(compile(ast.Module(body=[function], type_ignores=[]), str(g), "exec"), env)
cover = env["minimum_key_cover"]
count = 0
for nl, nr in ((3, 4), (4, 4)):
    for graph in range(1 << (nl * nr)):
        rows = [(graph >> (nr*i)) & ((1 << nr)-1) for i in range(nl)]
        lchosen, rchosen = cover(rows)
        best = nl
        for left in range(1 << nl):
            right = 0
            for i, row in enumerate(rows):
                if not (left >> i & 1):
                    right |= row
            best = min(best, left.bit_count() + right.bit_count())
        if len(lchosen) + rchosen.bit_count() != best or any(
            row & ~rchosen for i, row in enumerate(rows) if i not in lchosen
        ):
            raise SystemExit(f"wrong cover for {rows}: {lchosen}, {rchosen}, expected {best}")
        count += 1
# Every key is live on both sides, yet neither one-sided count is sharp.
left, right = cover([0b111, 0b001, 0b001])
if len(left) + right.bit_count() != 2:
    raise SystemExit("mixed-side cut failed")
print(f"KEY_COVER_PASS {count} bipartite graphs and a mixed-side control")
