#!/usr/bin/env python3
"""Independent exact controls for ThreeGap.lean (Erdos 650, length-3N lead).

Positive: gap_label_unique, hall_payment, eight_full_hall hold on exhaustive
small ranges. Falsifier: gap uniqueness fails without strict wide threshold;
hall conclusion fails without hloc. Boundary: 2a=N, m=s=r=g=8, hmain 42<44.
Explicit raises only; safe under python3 -O.
"""
import sys

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def gap(a, wide):
    return 2 * a if wide else a

# gap_label_unique exhaustive
n_gap = 0
for N in range(0, 41):
    for a in range(0, N + 1):
        for b in range(0, N + 1):
            for u in (False, True):
                for v in (False, True):
                    if u and not N < 2 * a:
                        continue
                    if v and not N < 2 * b:
                        continue
                    if gap(a, u) == gap(b, v):
                        check(a == b and u == v, f"gap unique N={N} a={a} b={b} u={u} v={v}")
                        n_gap += 1
check(n_gap > 0, "gap cases nonempty")

# falsifier: strictness load-bearing
check(gap(5, True) == gap(10, False) and 5 != 10, "boundary falsifier 2a=N")
check(gap(10, False) != gap(10, True), "a=N narrow vs wide")

# hall_payment + eight_full_hall exhaustive
n_hall = n_eight = 0
for m in range(1, 41):
    for s in range(1, m + 1):
        for r in range(1, m + 1):
            if not (r - 1) * (r - 2) < 6 * m - 4:
                continue
            for g in range(0, 41):
                if 6 * s - 4 <= g * (g - 1):
                    check(r <= m - s + g, f"hall m={m} s={s} r={r} g={g}")
                    n_hall += 1
    if m <= 8:
        for s in range(1, m + 1):
            for g in range(0, 21):
                if 6 * s - 4 <= g * (g - 1):
                    check(s <= g, f"eight m={m} s={s} g={g}")
                    n_eight += 1
check(n_hall > 0 and n_eight > 0, "hall cases nonempty")

# falsifier: hloc load-bearing; boundary hmain at m=r=8
check(not (8 <= 8 - 8 + 0), "hloc dropped falsifier")
check((8 - 1) * (8 - 2) == 42 and 42 < 6 * 8 - 4, "hmain boundary 42<44")
# hmain fails at m=r=9: 56 !< 50, so eight_full_hall cannot extend by this route
check(not (9 - 1) * (9 - 2) < 6 * 9 - 4, "m=9 hmain fails (f3(9) flip)")

print(f"PASS gap={n_gap} hall={n_hall} eight={n_eight} falsifiers=3 boundary=3")
