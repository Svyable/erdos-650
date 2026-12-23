#!/usr/bin/env python3
"""Controls for PerMarkThreaded.lean (Erdos 650 open-3N per-mark core).

Computational controls only; the Lean file is the proof.  Explicit
check() throughout, safe under python3 -O.
"""
def check(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")

def row_ok(N, r, h):
    return (h + 1) * r >= 3 * N and (h - 1) * r < 3 * N

def ranges(N, d, e):
    return N <= 3 * d and 2 * d < N and 3 * N <= 7 * e and 4 * e < 3 * N

# Positive: same-d ratio tuple consistent in isolation (Lemma 2 sharp):
# N=24, d=8, e=16=2d, gB=12, gC=20=gB+d, shape (8,5).
check(row_ok(24, 8, 8) and row_ok(24, 16, 5), "positive shape (8,5)")
check(ranges(24, 8, 16), "positive ranges")
check((20 - 12) % 8 == 0 and (2 * (20 - 12)) % 16 == 0, "positive C+B divisibility")
# Positive: genuine A+B pair (prior checker): N=34,d=12,e=15,y=297,B:27,A:33.
check(row_ok(34, 12, 8) and row_ok(34, 15, 6) and ranges(34, 12, 15), "positive A+B ranges")
check((297 - 27) % 15 == 0 and (297 + 27) % 12 == 0, "positive slot B")
check((297 - 33) % 12 == 0 and (297 + 33) % 15 == 0, "positive slot A")

# Falsifier scans (small N): no same-e pair, no A+B+C, no C+D+B tuples
# satisfying the Lean hypotheses; same-d tuples all force e=2d, gC=gB+d.
same_d = 0
for N in range(3, 121):
    for hd, he in [(8, 5), (8, 6), (7, 6)]:
        for d in range(1, N + 1):
            if not row_ok(N, d, hd):
                continue
            for e in range(1, N + 1):
                if e == d or not row_ok(N, e, he) or not ranges(N, d, e):
                    continue
                for gB in range(1, N):
                    if 2 * gB < N or (2 * gB) % d == 0 or (2 * gB) % e == 0:
                        continue
                    for gE in range(1, N):
                        if 4 * gE < 3 * N or gE == gB:
                            continue
                        if (gE - gB) % e == 0 and (2 * (gE - gB)) % d == 0:
                            check(False, f"same-e tuple {N=} {d=} {e=} {gB=} {gE=}")
                        if (gE - gB) % d == 0 and (2 * (gE - gB)) % e == 0:
                            same_d += 1
                            check(e == 2 * d and gE == gB + d,
                                  f"same-d not forced {N=} {d=} {e=} {gB=} {gE=}")
                if e == 2 * d:
                    for gA in range(1, N):
                        if 2 * gA < N or (2 * gA) % d == 0:
                            continue
                        for gB in range(1, N):
                            if 2 * gB < N:
                                continue
                            if (gA - gB) % d == 0 and (gA + gB) % d == 0:
                                check(False, f"ABC tuple {N=} {d=} {gA=} {gB=}")
                    for gB in range(1, N):
                        if 2 * gB < N:
                            continue
                        gC = gB + d
                        if 4 * gC < 3 * N or gC >= N:
                            continue
                        for gD in range(1, N):
                            if 4 * gD < 3 * N:
                                continue
                            if (gD + gB) % e == 0 and (2 * gC - gD) % e == 0:
                                check(False, f"CDB tuple {N=} {d=} {gB=} {gC=} {gD=}")
check(same_d > 0, "same-d positive tuples exist in scan")

# Boundary: row-range endpoints; e=3N/4 cannot have 5 hits (Lemma 4 edge).
check(row_ok(24, 8, 8), "d=N/3 allowed for 8 hits")
check(not row_ok(21, 9, 8), "d=3N/7 excluded for 8 hits")
check(row_ok(28, 12, 6), "e=3N/7 allowed for 6 hits")
check(not row_ok(20, 12, 6), "e=3N/5 excluded for 6 hits")
check(not row_ok(24, 18, 5) and row_ok(24, 17, 5), "e=3N/4 boundary for 5 hits")
check(ranges(24, 8, 16) and not ranges(24, 9, 18), "ranges boundary d=3N/8 excluded")


# --- Reduction claims 1-3 + right-edge mirror controls (2026-12-23) ---
# Positive: both-type k=2 step and one-type boundary g=N/2, edge g=3N/4.
check(2 * 15 == 30 and 15 < 24 and 24 <= 3 * 15, "both-type k=2 positive")
check(2 * 12 >= 24, "one-type g=N/2 boundary allowed")
check(4 * 18 >= 3 * 24 and 18 < 24, "edge g=3N/4 boundary allowed")
check(not (4 * 17 >= 3 * 24), "edge below 3N/4 excluded")

# Claim 1 falsifier scan: at most 2 both-type steps (k in {1,2,3},
# g<N, N<=3g, k*g=Delta) for every Delta, N<=120.
for N in range(3, 121):
    for Delta in range(1, 3 * N):
        gs = [g for g in range(1, N) if N <= 3 * g and Delta % g == 0
              and Delta // g in (1, 2, 3)]
        check(len(gs) <= 2, f"both-type >2 {N=} {Delta=} {gs=}")

# Claims 2-3 + both-edge triples: direct slot-set scan, window (0,3N),
# shapes (8,5)/(8,6)/(7,6), N<=34.  Per mark y, each slot holds <=1 step
# (uniqueness), no left triple A+B+C / A+B+D / A+C+D / C+D+B and no right
# triple A+B+C / A+B+D / A+C+D / B+C+D is simultaneously occupied.
def slot_sets(N, d, e, y, side):
    A, B, C, D = set(), set(), set(), set()
    for g in range(1, N):
        if 2 * g < N or (2 * g) % d == 0 or (2 * g) % e == 0:
            continue
        if 0 < y - g and y + g < 3 * N:  # interior
            if (y - g) % d == 0 and (y + g) % e == 0:
                if side == "L" and (y + 2 * g) % d == 0:
                    A.add(g)
                if side == "R" and (y - 2 * g) % e == 0:
                    A.add(g)
            if (y - g) % e == 0 and (y + g) % d == 0:
                if side == "L" and (y + 2 * g) % e == 0:
                    B.add(g)
                if side == "R" and (y - 2 * g) % d == 0:
                    B.add(g)
        if 4 * g >= 3 * N:
            if side == "L" and y - g <= 0:
                if (y + g) % d == 0 and (y + 2 * g) % e == 0:
                    C.add(g)
                if (y + g) % e == 0 and (y + 2 * g) % d == 0:
                    D.add(g)
            if side == "R" and y + g >= 3 * N:
                if (y - g) % d == 0 and (y - 2 * g) % e == 0:
                    C.add(g)
                if (y - g) % e == 0 and (y - 2 * g) % d == 0:
                    D.add(g)
    return A, B, C, D

triples_seen = 0
for N in range(3, 35):
    for hd, he in [(8, 5), (8, 6), (7, 6)]:
        for d in range(1, N + 1):
            if not row_ok(N, d, hd):
                continue
            for e in range(1, N + 1):
                if e == d or not row_ok(N, e, he):
                    continue
                for y in range(1, 3 * N):
                    for side in ("L", "R"):
                        A, B, C, D = slot_sets(N, d, e, y, side)
                        check(len(A) <= 1 and len(B) <= 1 and len(C) <= 1
                              and len(D) <= 1,
                              f"slot not unique {N=} {d=} {e=} {y=} {side=}")
                        occ = [bool(A), bool(B), bool(C), bool(D)]
                        check(sum(occ) <= 2,
                              f"three slots occupied {N=} {d=} {e=} {y=} {side=} {occ=}")
                        triples_seen += sum(occ)
check(triples_seen > 0, "slot scan nonempty (positive control)")

print(f"CONTROLS_PASS positive=6 falsifier_scan_N<=120 same_d_tuples={same_d} boundary=6 reduction_claims=pass both_edges_slot_scan_N<=34")
