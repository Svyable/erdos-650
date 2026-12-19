"""Check the actual P15_4_10_0 equal-step witness and exact span failure cases."""
import ast
from fractions import Fraction
import random
from pathlib import Path

gen = Path(__file__).with_name("gen.py")
span = [n for n in ast.parse(gen.read_text()).body
        if isinstance(n, ast.FunctionDef) and n.name in ("exact_eliminator", "exact_span")]
scope = {"Fraction": Fraction}
exec(compile(ast.Module(body=span, type_ignores=[]), str(gen), "exec"), scope)
exact_span = scope["exact_span"]
exact_eliminator = scope["exact_eliminator"]

def check(rows, target, expected=True):
    coeff = exact_span(rows, target)
    if (coeff is not None) != expected:
        raise ValueError("wrong exact span decision")
    support = set(target).union(*(set(r) for r in rows))
    if coeff is not None and any(sum(r.get(k, 0)*c for r,c in zip(rows, coeff))
                                 != target.get(k, 0) for k in support):
        raise ValueError("invalid exact span reconstruction")

# Independent and dependent rows from the first failing real leaf.
rows = [{3: 1, 4: -2, 7: 1},
 {3: 1, 4: -1, 7: -1, 9: 1},
 {3: 1, 4: -1, 9: -1, 11: 1},
 {3: 1, 7: -2, 11: 1},
 {},
 {3: 1, 7: -2, 11: 1},
 {3: 1, 8: -2, 12: 1},
 {},
 {3: 1, 8: -2, 12: 1},
 {3: 1, 6: -2, 10: 1},
 {},
 {3: 1, 6: -2, 10: 1},
 {2: 1, 6: -2, 11: 1},
 {},
 {2: 1, 6: -2, 11: 1},
 {2: 1, 8: -2, 13: 1},
 {},
 {2: 1, 8: -2, 13: 1},
 {2: 1, 5: -2, 9: 1},
 {2: 1, 5: -2, 9: 1},
 {2: 1, 5: -1, 9: -1, 12: 1},
 {2: 1, 4: -2, 8: 1},
 {2: 1, 4: -2, 8: 1},
 {2: 1, 4: -1, 8: -1, 10: 1},
 {2: 1, 9: -2, 14: 1},
 {},
 {2: 1, 9: -2, 14: 1},
 {1: 1, 7: -2, 13: 1},
 {},
 {1: 1, 7: -2, 13: 1},
 {1: 1, 6: -2, 12: 1},
 {},
 {1: 1, 6: -2, 12: 1},
 {1: 1, 5: -2, 10: 1},
 {},
 {1: 1, 5: -2, 10: 1}]
target = {8: 1, 3: -1, 5: -1, 1: 1}
check(rows, target)
check([{0:2,1:1},{0:2,1:1},{1:-3}], {0:1})
check([{0:2,1:1},{0:4,1:2}], {0:1}, False)
check([{}, {1:2}], {0:0})
rng = random.Random(650)
for i in range(1024):
    rows = [{k:rng.randrange(-8,9) for k in range(7)} for _ in range(i%11)]
    coeff = [Fraction(rng.randrange(-8,9),rng.randrange(1,15)) for _ in rows]
    v = {k:sum(row[k]*c for row,c in zip(rows,coeff)) for k in range(7)}
    check(rows, v)
    check(rows, dict(v)|{7:1}, False)
    # Equal quotient shadows must agree, even when their row history is omitted.
    shift = {k: rng.randrange(-8, 9) for k in range(8)}
    moved = {k: shift[k] + v.get(k, 0) for k in shift}
    shadow = exact_eliminator(rows, history=False)
    if shadow(shift)[0] != shadow(moved)[0]:
        raise ValueError("row-span translate changed its shadow")
    if shadow(shift)[0] == shadow(moved | {7: moved[7]+1})[0]:
        raise ValueError("independent coordinate did not change its shadow")
print("2052 exact-span and 2048 quotient-shadow controls passed")
