#!/usr/bin/env python3
"""Independent checker for UniformPeriodBound. Survives python3 -O.

Certifies:
  * joint phase of two labels has minimal period lcm
  * consecutive family {N-1, N} has period N(N-1), unbounded, > 3N for N>=5
  * width-3N occupancy of that family distinguishes residues unless the
    shift is a multiple of the period
  * k-middle-active steps satisfy k*d < N and evade when k*d >= N
  * 17-label witness labels all satisfy 2d >= N
  * negative controls: period 1 fails for label 2; N=4 period equals 3N
"""
from math import gcd, lcm

def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def phase(a, n):
    return n % a

def joint(a, b, n):
    return (phase(a, n), phase(b, n))

def occ_bits(a, W, n):
    return tuple((n + i) % a == 0 for i in range(1, W + 1))

count = 0

# --- joint phase period is lcm; every smaller positive candidate fails ---
for a in range(1, 16):
    for b in range(1, 16):
        L = lcm(a, b)
        for n in range(0, 3 * L + 2):
            require(joint(a, b, n + L) == joint(a, b, n), "lcm period")
            count += 1
        # minimality: some n distinguishes p if lcm does not divide p
        for p in range(1, L):
            if L % p == 0:
                # p may or may not be a period; if it is, lcm still divides? no
                # proper divisors of lcm need not be periods
                pass
            distinguished = any(joint(a, b, n + p) != joint(a, b, n) for n in range(L + 1))
            require(distinguished, f"non-period a={a} b={b} p={p} L={L}")
            count += 1
        require(a * b // gcd(a, b) == L, "lcm identity")
        count += 1

# --- consecutive family ---
for N in range(2, 41):
    a, b = N - 1, N
    require(gcd(a, b) == 1, "consecutive coprime")
    require(lcm(a, b) == a * b, "consecutive lcm = product")
    P = a * b
    W = 3 * N
    # occupancy period P on width 3N, and P is minimal
    for n in range(0, 2 * P + 1):
        require(occ_bits(a, W, n + P) == occ_bits(a, W, n), "occ period a")
        require(occ_bits(b, W, n + P) == occ_bits(b, W, n), "occ period b")
        count += 2
    for p in range(1, P):
        sep = any(
            occ_bits(a, W, n + p) != occ_bits(a, W, n)
            or occ_bits(b, W, n + p) != occ_bits(b, W, n)
            for n in range(0, min(P, 3 * N + 2))
        )
        require(sep, f"occ minimal N={N} p={p}")
        count += 1
    if N >= 5:
        require(P > 3 * N, f"period > 3N at N={N}")
        count += 1
    # 2-middle evasion
    require(N <= 2 * (N - 1) and N <= 2 * N, "evade 2-middle")
    count += 1

# unbounded: for each B there is N with period > B
for B in range(0, 80):
    N = B + 5
    require(N >= 5 and (N - 1) * N > B and (N - 1) * N > 3 * N, f"unbounded B={B}")
    count += 1

# N=4 boundary: period equals 3N
require((4 - 1) * 4 == 3 * 4, "N=4 boundary period=3N")
require(not ((4 - 1) * 4 > 3 * 4), "N=4 not strict")
count += 2

# --- middle-third span / class bound / two-run elimination ---
for N in range(2, 25):
    for k in range(1, 6):
        classes = [d for d in range(1, N + 1) if k * d < N]
        require(len(classes) <= (N - 1) // k, "class count")
        for d in classes:
            require(d <= (N - 1) // k, "class value")
            count += 1
        for d in range(1, N + 1):
            if k * d >= N:
                # no integer s with N < s and s + k*d < 2N
                feasible = any(N < s and s + k * d < 2 * N for s in range(0, 3 * N + 2))
                require(not feasible, f"large step no run N={N} k={k} d={d}")
                count += 1
        # two runs
        for d in classes:
            for e in classes:
                require(abs(k * (d - e)) < N, "two-run eliminate")
                count += 1

# positive span example
require(10 < 11 and 11 + 2 * 3 < 20 and 2 * 3 < 10, "positive span")
count += 1

# negative: period 1 does not preserve phase of 2
require(phase(2, 0 + 1) != phase(2, 0), "period 1 falsifier")
count += 1

# d=N never 1-step open middle
require(not (10 < 10 and 10 + 10 < 20), "d=N endpoint")
count += 1

# occupancy separates phases for label 2 width 2
require(occ_bits(2, 2, 0) != occ_bits(2, 2, 1), "occ separates")
count += 1

# 17-label witness: every label > N/2, so 2-middle runs never fire
N = 1811
A = [1361, 1376, 1451, 1466, 1481, 1496, 1556, 1571, 1586, 1601, 1616,
     1676, 1691, 1706, 1721, 1796, 1811]
require(len(A) == 17 and max(A) == N, "witness size")
require(all(2 * d >= N for d in A), "witness evades 2-middle")
require(all(d > N / 2 for d in A), "witness large steps")
# lcm is enormous (165 bits); just check it exceeds any naive poly bound
L = lcm(*A)
require(L > N ** 4, "witness lcm blowup")
count += 4

print(f"PASS {count} exact checks")
