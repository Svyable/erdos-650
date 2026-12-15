#!/usr/bin/env python3
"""Finite controls for research/f3/F3Nine.lean (Erdos #650 at length 3N).

This checker is NOT the proof.  It mirrors the Lean slot selection exactly
(integer left endpoint z = floor(x); the Lean wrapper transports to real x)
and exercises positive, falsifier and boundary controls:

  positive : slot pairs lie in (z, z+3N), are divisible, have width 1 or 2
             (width 2 only when N < 2a), satisfy the exact cost identity
             |slots| + 2[good] + 4[a=N] + [2a=N] = 5 and the base bound;
             ordered selected pairs are distinct across all a in [1,N]
             (hence across every subset); good triples land one point in
             each third; |Gamma(S)| >= |S| for all |S| <= 9 in the finite
             range below (Hall, hence perfect matching there).
  falsifier: the same neighbourhood test DOES fail for a shorter interval
             (length N instead of 3N), and the pair-distinctness mechanism
             DOES collide if an outer (width-2) slot is wrongly allowed at
             2a = N against the adjacent slot of a = N -- the strict
             threshold the Lean `slot_width` encodes.
  boundary : a = N (one slot), 2a = N (four slots, no outer pair), the good
             threshold equality z+3N = first+3a (included in Good), strict
             interval endpoints, and m = 10, where the arithmetic system
             used for m <= 9 becomes feasible (the method stops at 9;
             this says nothing about the truth of f3(10) = 10).

Explicit raises only (no bare assert), so `python3 -O` checks identically.
"""
import itertools
import sys


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def first(z, a):
    return a * (z // a + 1)


def good(N, z, a):
    return a < N and N < 2 * a and z + 3 * N <= first(z, a) + 3 * a


def slots(N, z, a):
    if a == N:
        return [(0, 1)]
    if 2 * a < N:
        return [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]
    if 2 * a == N:
        return [(0, 1), (1, 1), (2, 1), (3, 1)]
    if good(N, z, a):
        return [(0, 1), (1, 1), (0, 2)]
    return [(0, 1), (1, 1), (0, 2), (2, 1), (1, 2)]


def pair(z, a, slot):
    lo = first(z, a) + slot[0] * a
    return lo, lo + slot[1] * a


def neighbours(N, z, S, length=None):
    if length is None:
        length = 3 * N
    return {b for b in range(z + 1, z + length) if any(b % a == 0 for a in S)}


def main():
    counts = {}

    # ---- positive: slot geometry, cost identity, multiples table ----
    n = 0
    for N in range(1, 61):
        for z in range(1, 121):
            for a in range(1, N + 1):
                sl = slots(N, z, a)
                for slot in sl:
                    lo, hi = pair(z, a, slot)
                    check(z < lo < hi < z + 3 * N, f"slot bounds N={N} z={z} a={a}")
                    check(lo % a == 0 and hi % a == 0, "slot divisibility")
                    check(slot[1] in (1, 2), "slot width")
                    if slot[1] == 2:
                        check(N < 2 * a, "width 2 needs N < 2a")
                check(len(sl) + 2 * good(N, z, a) + 4 * (a == N) + (2 * a == N) == 5,
                      f"cost identity N={N} z={z} a={a}")
                check(3 <= len(sl) + 2 * (a == N), "base bound")
                mult = sum(1 for b in range(z + 1, z + 3 * N) if b % a == 0)
                lower = 2 if a == N else 3 if 4 * a >= 3 * N else 4 if 2 * a > N \
                    else 5 if 2 * a == N else 6
                check(mult >= lower, f"multiples table N={N} z={z} a={a} mult={mult}")
                n += 1
    counts["slot/cost/multiples cases"] = n

    # ---- positive: ordered-pair distinctness across all a (=> all subsets) ----
    n = 0
    for N in range(1, 41):
        for z in range(1, 81):
            seen = {}
            for a in range(1, N + 1):
                for slot in slots(N, z, a):
                    lo, hi = pair(z, a, slot)
                    for ordered in ((lo, hi), (hi, lo)):
                        check(ordered not in seen,
                              f"pair collision N={N} z={z} {ordered} {seen.get(ordered)} vs {(a, slot)}")
                        seen[ordered] = (a, slot)
                    n += 1
    counts["selected pairs distinct"] = n

    # ---- positive: good triples, one point per third ----
    n = 0
    for N in range(1, 81):
        for z in range(1, 161):
            for a in range(1, N + 1):
                if good(N, z, a):
                    b = first(z, a)
                    check(z < b <= z + N, "good first in left third")
                    check(z + N < b + a <= z + 2 * N, "good second in middle third")
                    check(z + 2 * N < b + 2 * a < z + 3 * N, "good third in right third")
                    n += 1
    counts["good triples placed"] = n
    check(n > 0, "good cases actually exercised")

    # ---- positive: eight points, at most five AP triples (2,3,3) shapes ----
    n = 0
    worst = 0
    for sizes in ((2, 3, 3), (3, 2, 3), (3, 3, 2)):
        for L in itertools.combinations(range(10), sizes[0]):
            for M in itertools.combinations(range(10), sizes[1]):
                for R in itertools.combinations(range(10), sizes[2]):
                    t = sum(1 for x in L for y in M for w in R if x + w == 2 * y)
                    worst = max(worst, t)
                    n += 1
    check(worst <= 5, f"eight-point cap violated: {worst}")
    counts["(2,3,3) coordinate sets, max triples"] = (n, worst)

    # ---- positive: Hall neighbourhood bound, all |S| <= 9, finite range ----
    n = 0
    for N in range(1, 13):
        for z in range(1, 37):
            for k in range(0, min(9, N) + 1):
                for S in itertools.combinations(range(1, N + 1), k):
                    check(len(neighbours(N, z, S)) >= k,
                          f"Hall fails N={N} z={z} S={S}")
                    n += 1
    counts["Hall subsets |S|<=9"] = n

    # ---- falsifier 1: shorter interval really can obstruct ----
    G = neighbours(9, 9, (6, 7, 8, 9), length=9)
    check(G == {12, 14, 16} and len(G) < 4, f"length-N control changed: {G}")

    # ---- falsifier 2: outer slot at 2a=N collides with a=N adjacent slot ----
    # N=10, z=10: a=5 first multiple 15, wrongly-allowed outer pair (15,25);
    # a=10 first multiple 20 -- no.  Search a concrete collision instead:
    found = None
    for N in range(2, 61, 2):
        a = N // 2
        for z in range(1, 201):
            lo, hi = pair(z, a, (0, 2))          # forbidden slot
            lo2, hi2 = pair(z, N, (0, 1))        # a = N slot
            if (lo, hi) == (lo2, hi2):
                found = (N, z, a, (lo, hi))
                break
        if found:
            break
    check(found is not None, "expected a 2a=N outer-slot collision example")
    counts["falsifier collision (N,z,a,pair)"] = found

    # ---- boundary: a=N, 2a=N, good-threshold equality, strict endpoints ----
    check(slots(7, 3, 7) == [(0, 1)], "a=N has exactly one slot")
    check(len(slots(10, 3, 5)) == 4 and all(w == 1 for _, w in slots(10, 3, 5)),
          "2a=N: four adjacent slots, no outer pair")
    eq = [(N, z, a) for N in range(2, 81) for z in range(1, 201)
          for a in range(1, N) if N < 2 * a and z + 3 * N == first(z, a) + 3 * a]
    check(eq and all(good(N, z, a) for N, z, a in eq),
          "good threshold equality is included in Good")
    counts["good-threshold equality cases"] = len(eq)
    # endpoints z and z+3N themselves are never neighbours, even if divisible
    check(9 not in neighbours(9, 9, (9,)) and 36 not in neighbours(9, 9, (9,)),
          "open interval endpoints excluded")

    # ---- boundary m=10: the m<=9 arithmetic system becomes feasible ----
    # Variables: s=10, g=9, P selected pairs, t good, r=[N in S], h=[2a=N count].
    # Constraints actually used: 2P <= g(g-1), 3s <= P+2r,
    # P + 2t + 4r + h = 5s, t <= 5 (eight-point cap at g=8 does not apply;
    # even imposing t<=6 from (3,3,3) products), r,h in {0,1}.
    feas = [(P, t, r, h) for P in range(51) for t in range(7)
            for r in (0, 1) for h in (0, 1)
            if 2 * P <= 9 * 8 and 30 <= P + 2 * r and P + 2 * t + 4 * r + h == 50]
    check(feas, "m=10 arithmetic should be feasible (method stops at 9)")
    # ...while at s=9, g=8 it is infeasible even before the thirds cap t<=5
    # is replaced by t<=6: with t<=5 it must be empty.
    infeas = [(P, t, r, h) for P in range(46) for t in range(6)
              for r in (0, 1) for h in (0, 1)
              if 2 * P <= 8 * 7 and 27 <= P + 2 * r and P + 2 * t + 4 * r + h == 45]
    check(not infeas, f"s=9,g=8 system must be infeasible, got {infeas}")
    counts["m=10 feasible (P,t,r,h) examples"] = feas[:3]

    for k, v in counts.items():
        print(f"{k}: {v}")
    print("PASS check_f3_full (finite controls only; proof is the Lean file)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
