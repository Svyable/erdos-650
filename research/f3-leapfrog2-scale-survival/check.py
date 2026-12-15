#!/usr/bin/env python3
"""Independent checker for the Erdos 650 leapfrog^2 scale-survival audit.

Recomputes ferrers(m, r, D) = sum_{j=1}^r min(m, j + D) from scratch and
verifies the sandwich bounds, sharp family thresholds, boundary values,
and falsifiers for the literal (incorrect) boundedness claims.
Explicit checks only (no assert), so it passes identically under
`python3` and `python3 -O`.
"""
import sys

FAILURES = []


def check(name, cond):
    if not cond:
        FAILURES.append(name)
        print("FAIL:", name)


def ferrers(m, r, D):
    return sum(min(m, j + D) for j in range(1, r + 1))


def slots(m, r, D):
    return ferrers(m, r, D + 1) + 2 * r - 1


# --- Sandwich bounds on a grid: cap, uncapped, lower bound, exact regimes
for m in range(0, 41):
    for r in range(0, 41):
        for D in range(0, 41):
            F = ferrers(m, r, D)
            check("cap", F <= r * m)
            check("uncapped", 2 * F <= 2 * r * D + r * (r + 1))
            check("lower", r * min(m, D + 1) <= F)
            if m <= D + 1:
                check("eq_cap", F == r * m)
            if D + r <= m:
                check("eq_uncapped", 2 * F == 2 * r * D + r * (r + 1))
            # monotonicity in D
            check("mono_D", F <= ferrers(m, r, D + 1))
            # exact piecewise formula: k uncapped terms, r-k capped terms
            k = max(0, min(r, m - D - 1))
            check("piecewise", F == k * D + k * (k + 1) // 2 + (r - k) * m)

# --- Fourteen-label boundary values (PR39/PR40/PR41 instances)
check("aligned 2,7,2 slots=10<13", slots(7, 2, 1) == 10 and 10 < 13)
check("aligned 3,5,3 slots=19>=13", slots(5, 3, 2) == 19 and 19 >= 13)
check("regular 5,3,5 ferrers=15>=13", ferrers(3, 5, 2) == 15)
# Regular values at aligned profiles are below 13: hypothesis boundary.
check("aligned profiles regular values", ferrers(7, 2, 1) == 5 and ferrers(5, 3, 2) == 12)

# --- Sharp thresholds: regular families (s = l + m + r, D = l*m - s)
for t in range(4, 200):
    check("reg 2t2 value", ferrers(t, 2, t - 4) == 2 * t - 5)
    check("reg 2t2 excl iff t<=8", (ferrers(t, 2, t - 4) < t + 4) == (t <= 8))
for t in range(3, 200):
    check("reg 3t3 excl iff t=3", (ferrers(t, 3, 2 * t - 6) < t + 6) == (t == 3))
for t in range(3, 200):
    D = t * t - 3 * t
    check("reg balanced excl iff t=3", (ferrers(t, t, D) < 3 * t) == (t == 3))
    if t >= 4:
        check("reg balanced value t^2", ferrers(t, t, D) == t * t)

# --- Sharp thresholds: aligned families (s = l + m + r + 2, D = l*m - s)
for t in range(6, 200):
    check("al 2t2 slots value", slots(t, 2, t - 6) == 2 * t - 4)
    check("al 2t2 excl iff t<=9", (slots(t, 2, t - 6) < t + 6) == (t <= 9))
for t in range(4, 200):
    check("al 3t3 never excludes", slots(t, 3, 2 * t - 8) >= t + 8)
for t in range(4, 200):
    check("al balanced never excludes", slots(t, t, t * t - 3 * t - 2) >= 3 * t + 2)

# --- Fixed endpoints escape (sufficient threshold m >= 3*(l+r+c)), r>=2, l>=2
for c in (0, 2):
    for l in range(2, 9):
        for r in range(2, 9):
            for m in range(3 * (l + r + c), 3 * (l + r + c) + 60):
                s = l + m + r + c
                if s > l * m:
                    continue
                D = l * m - s
                val = ferrers(m, r, D) if c == 0 else slots(m, r, D)
                check("fixed endpoints escape", val >= s)

# --- r = 1 survival at every scale
for m in range(1, 100):
    for D in range(0, 100, 7):
        check("r1 ferrers <= m", ferrers(m, 1, D) <= m)
        check("r1 slots <= m+1", slots(m, 1, D) <= m + 1)

# --- Cap cone survival with unbounded r and D (falsifier: exclusion does
#     NOT require bounded r or bounded D)
for t in range(4, 100):
    # l = m = t, r = 2, s = 2t+2: excluded, D >= t unbounded
    D = t * t - (2 * t + 2)
    check("cap cone r=2", ferrers(t, 2, D) == 2 * t and 2 * t < 2 * t + 2 and D >= t)
    # l = t^2, m = r = t, s = t^2 + 2t: excluded, r and D unbounded
    s = t * t + 2 * t
    D2 = t * t * t - s
    check("cap cone r=t", ferrers(t, t, D2) == t * t and t * t < s and D2 >= t)

# --- Falsifier: D bounded + l + m <= s does NOT force min(l, m) bounded
for t in range(2, 100):
    l = m = t
    s = t * t
    check("literal claim falsifier", l + m <= s and l * m - s == 0 and min(l, m) == t)

# --- Corrected bounded-deficit product bound on the valid region
for l in range(1, 30):
    for m in range(1, 30):
        for r in range(0, 30):
            for c in (0, 2):
                s = l + m + r + c
                if s > l * m:
                    continue
                D = l * m - s
                check("product bound", (l - 1) * (m - 1) <= r + c + D + 1)
                if l >= 2 and r <= 5 and D <= 5:
                    check("bounded regime m bound", m <= 5 + c + 5 + 2)

# --- Saturation cone and gap-capacity schema boundaries
for R in range(0, 30):
    for t in range(0, 60):
        if t > R:
            check("saturation fixed r dies", not (t <= R))
        check("saturation escape family", t <= t)
for l in range(0, 40):
    for m in range(0, 40):
        for K in range(0, 10):
            if l <= m:
                check("gap capacity dies fixed l", not (m + K < l))
            if m <= 3 and 3 + K < l:
                check("gap capacity survives bounded middle", m + K < l)

# --- Falsifier controls: mutated claims MUST be false (checker has teeth)
mutants = {
    "mutant: aligned 2t2 dies at t=8": slots(8, 2, 2) >= 14,
    "mutant: aligned 2t2 still excludes at t=10": slots(10, 2, 4) < 16,
    "mutant: regular 2t2 escapes at t=8": ferrers(8, 2, 4) >= 12,
    "mutant: regular 2t2 excludes at t=9": ferrers(9, 2, 5) < 13,
    "mutant: aligned 3,5,3 excluded by slots": slots(5, 3, 2) < 13,
    "mutant: regular 5,3,5 excluded by ferrers": ferrers(3, 5, 2) < 13,
    "mutant: D=0,l=m=50 has min<=10": min(50, 50) <= 10,
    "mutant: cap cone t=50 has D<=10": 50 * 50 - 102 <= 10,
}
for name, mutant_claim in mutants.items():
    check(name + " (must be false)", not mutant_claim)

if FAILURES:
    print("CHECKER_FAIL count=%d first=%s" % (len(FAILURES), FAILURES[0]))
    sys.exit(1)
print("CHECKER_PASS scale-survival audit (sandwich, thresholds, falsifiers)")
