#!/usr/bin/env python3
"""Exact controls for the f3(10) attack (Erdos 650, length 3N).

Enumerates every count tuple (p0,p1,t,u,r) allowed by the selected-pair
budget and every thirds pattern at g=9; verifies the claims certified
in F3TenCore.lean, plus falsifier controls showing each hypothesis is
load-bearing. Explicit raises only; safe under python3 -O.
"""
from collections import Counter
from itertools import combinations


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# --- count tuples -------------------------------------------------------
sols = []
for p0 in range(11):
    for p1 in range(2):          # at most one a = N/2
        for u in range(11):
            for r in range(2):   # r = 1 iff N in A
                t = 10 - p0 - p1 - u - r
                if t < 0:
                    continue
                cost = 2 * p0 + p1 + 2 * u - 2 * r
                if cost <= 6:    # P >= 30 + cost, P <= C(9,2) = 36
                    sols.append((p0, p1, t, u, r, cost))

check(len(sols) == 41, f"tuple count {len(sols)} != 41")
check(all(t >= 5 for (_, _, t, _, _, _) in sols), "t >= 5")
check(all(t >= 7 for (_, _, t, _, r, _) in sols if r == 0), "r=0 => t>=7")
check(all(r == 1 and cost >= 5
          for (_, _, t, _, r, cost) in sols if t == 5),
      "t=5 near-saturated: r=1, P>=35")
# min selected-pair lower bound 30+cost per t
min_p = {}
for (_, _, t, _, _, cost) in sols:
    min_p[t] = min(min_p.get(t, 99), 30 + cost)
check(min_p == {5: 35, 6: 33, 7: 31, 8: 29, 9: 28, 10: 30},
      f"min P lower bounds {min_p}")

# falsifiers: each hypothesis load-bearing
check(0 + 6 + 4 + 0 + 0 == 10 and 6 <= 6,
      "dropping p1<=1 allows t=4 (six copies of N/2)")
check(not (2 * 10 <= 6), "dropping budget allows t=0, u=10")
check(6 * 10 <= 8 * 7 + 4, "pair count alone allows g=8 at s=10")

# --- thirds patterns ----------------------------------------------------
patterns = {}
for l in range(10):
    for m in range(10 - l):
        rho = 9 - l - m
        patterns[(l, m, rho)] = min(l * m, m * rho, l * rho)
check([p for p, v in patterns.items() if v >= 7] == [(3, 3, 3)],
      "t>=7 forces thirds (3,3,3)")
check(sorted(p for p, v in patterns.items() if v >= 5) ==
      [(2, 3, 4), (2, 4, 3), (3, 2, 4), (3, 3, 3),
       (3, 4, 2), (4, 2, 3), (4, 3, 2)],
      "t>=5 thirds patterns")

# --- abstract thirds-offset grid (finite, suggestive only) ---------------
# Good triples in offset coordinates: X,Y,Z 3-subsets of (0,N],
# x+z=2y with 0 < x-y <= N/4.  On a 12-grid the max triple count is 5,
# below the t>=7 needed in the r=0 case.  Finite check, NOT a proof
# for real offsets.
best = 0
grid_sets = list(combinations(range(1, 13), 3))
for X in grid_sets:
    for Y in grid_sets:
        vals = [2 * y - x for x in X for y in Y if 0 < x - y <= 3]
        if len(vals) <= best:
            continue
        top3 = sum(sorted(Counter(vals).values(), reverse=True)[:3])
        best = max(best, top3)
check(best == 5, f"12-grid max transversal AP triples {best} != 5")

print(f"PASS tuples={len(sols)} minP={min_p} thirds_patterns="
      f"{sum(1 for v in patterns.values() if v >= 5)} grid_max_triples={best} "
      f"falsifiers=3")
