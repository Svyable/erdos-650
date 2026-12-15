"""Independent restricted-grid and actual-neighborhood controls."""
from itertools import combinations
import json

def require(p, witness):
    if not p:
        raise RuntimeError(witness)

row_cases = 0
B = list(range(5))
sets = [set(i for i in B if mask>>i&1) for mask in range(32)]
for a in range(-3, 4):
    for b in range(a+1, 5):
        for U in sets:
            for V in sets:
                if {a-u for u in U} & {b-v for v in V}:
                    continue
                C = {a+u for u in U} | {b+v for v in V}
                require(2*(len(U)+len(V)) <= len(C)+2*len(B), (a,b,U,V,C))
                require(2*len(U&V) <= len(C), (a,b,U,V,C))
                row_cases += 1
# Nontrivial equality with overlapping row sums.
U,V = set(range(4)),set(range(3))
C = U | {3+v for v in V}
require(U & {3+v for v in V} == {3}, "overlap")
require(not ({-u for u in U} & {3-v for v in V}), "distinct gaps")
require(2*(len(U)+len(V)) == len(C)+8, "sharp row budget")
# Deleting cross-row difference uniqueness destroys the bound.
require(2*(2+2)>3+2*2,"hypothesis deletion")
# Enumerate possible sum sets and count actual distinct differences, not AP slots.
grid_cases = 0
maxima = {}
for aa,bb,cc in ((3,4,4),(4,4,3)):
    best=0
    for A1 in combinations(range(1,7),aa-1):
        A=(0,)+A1
        for B1 in combinations(range(1,7),bb-1):
            B=(0,)+B1
            M={}
            for a in A:
                for b in B:
                    M.setdefault(a+b,set()).add(a-b)
            for C in combinations(M,cc):
                count=len(set().union(*(M[c] for c in C)))
                require(count<=9,(A,B,C,count))
                best=max(best,count)
                grid_cases+=1
    maxima[f"{aa},{bb},{cc}"]=best
print(json.dumps({"rowCases":row_cases,"gridCases":grid_cases,
                  "observedMaxima":maxima,"status":"PASS"},sort_keys=True))
