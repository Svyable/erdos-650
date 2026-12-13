"""Exact CRT and quotient replay. No scan of the enormous interval."""
from itertools import permutations
from math import factorial, gcd
from pathlib import Path
import re

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

here = Path(__file__).resolve().parent
original = (here.parent / "f3-triangles" / "F3Nine.lean").read_text()
pinned = (here / "PinnedDefinitions.lean").read_text()
start = original.index("def Good (m r : ℕ) : Prop :=")
end = original.index("\n", original.index("noncomputable def f3 (m : ℕ) : ℕ :=", start))
require(original[start:end] in pinned, "canonical statement differs")
lean = (here / "FinalGadgets.lean").read_text()
fixtures = {}
for n in (17, 18, 19):
    line = lean.split(f"def P{n} :", 1)[1].split("\n\ndef ", 1)[0]
    if n == 19:
        line = line.split("\n\ntheorem ", 1)[0]
    fixtures[n] = [tuple(map(int, p)) for p in re.findall(r"\((\d+),(\d+)\)", line)]
fixtures[20] = list(permutations([0, 1, 4, 5, 16], 2))
q = factorial(63)
m = 190*q + 1
N = m + 63*q
for n, edges in fixtures.items():
    labels = [m + q*(2*w+v) for w, v in edges]
    require(len(labels) == len(set(labels)) == n, f"{n}: label count")
    X, P = 0, 1
    for (w, _), a in zip(edges, labels):
        require(gcd(P, a) == 1, f"{n}: coprimality")
        X += P*((q*2*w-X)*pow(P, -1, a) % a)
        P *= a
    X += P*(m+1)
    x = X-m
    require(x >= 1, f"{n}: positive start")
    marks = set()
    for (w, v), a in zip(edges, labels):
        require((X-q*2*w) % a == 0, f"{n}: residue")
        first = x//a + 1
        last = (x+3*N-1)//a
        require(last-first == 2, f"{n}: exactly 3 marks")
        exact = {a*k for k in range(first, last+1)}
        formula = {X-2*q*w, X+m+q*v, X+2*m+2*q*(w+v)}
        require(exact == formula, f"{n}: wrong marks")
        marks.update(exact)
    require(len(marks) == n-1, f"{n}: unexpected union size")
    # Independent maximum matching of the quotient-derived menus.
    menus = [[a*k for k in range(x//a+1, (x+3*N-1)//a+1)] for a in labels]
    owner = {}
    def augment(i, seen):
        for b in menus[i]:
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = i
                return True
        return False
    rank = sum(augment(i, set()) for i in range(n))
    require(rank == n-1, f"{n}: unexpected matching size")
    if n == 17:
        for deleted in range(n):
            owner.clear()
            after = sum(augment(i,set()) for i in range(n) if i != deleted)
            require(after == n-1, f"17: deletion {deleted} not fully matchable")
    print(f"{n} distinct labels; {len(marks)} actual marks; matching rank {rank}; "
          f"pool sizes {[len({w for w,v in edges}), len({v for w,v in edges}), len({w+v for w,v in edges})]}")
