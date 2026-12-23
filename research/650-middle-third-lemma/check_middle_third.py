#!/usr/bin/env python3
"""Independent exact-rational checker for MiddleThirdLemma (survives -O)."""
from fractions import Fraction as F

def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

count = 0
# middle_hit_neighbors + run_span + elimination over rational grid
for N in [F(1), F(10), F(7, 2)]:
    for di in range(1, 21):
        d = N * di / 20
        for yi in range(1, 40):
            y = N + N * yi / 40
            require(0 < y - d < 3 * N and 0 < y + d < 3 * N, "neighbors")
            count += 1
    for k in range(1, 9):
        for di in range(1, 30):
            for ei in range(1, 30):
                d, e = F(di, 10), F(ei, 10)
                sA = N + F(1, 10)
                sB = N + F(2, 10)
                if sA + k * d < 2 * N and sB + k * e < 2 * N:
                    require(k * d < N and k * e < N, "span")
                    require(-N < k * (d - e) < N, "eliminate")
                    count += 1
                if sA <= sB and sB + k * e <= sA + k * d:
                    require(e <= d, "compare")
                    count += 1
# falsifier: d=N aligned endpoints not in open middle third
require(not (10 < 10 < 20), "endpoint falsifier")
# boundary positive
require(0 < 11 - 10 and 11 + 10 < 30, "boundary")
print(f"PASS {count} exact checks")
