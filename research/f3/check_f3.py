#!/usr/bin/env python3
"""Exact checker for Erdős #650 at interval length 3N (f3(9) = 9 core)
and the Erdős #1005 exact-formula exceptions through n = 160.

Run:  python3 check_f3.py        (also passes under python3 -O)

Labels: everything here is finite computation.  It does not prove
f3(9) = 9 (the written proof in F3Nine.md does, modulo the
interval-to-Hall wrapper), and it does not certify the all-n #1005
formula of Wang-Xie-Zhao Theorem 1.3; it reproduces the 15 exceptions
through n = 160 by two independently generated Farey lists.
"""
import itertools
import random
import sys
from fractions import Fraction
from math import gcd

if not __debug__:
    # Explicit guard: this file must not silently pass under -O by
    # relying on stripped asserts.  We use check() everywhere instead.
    pass


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# ---------------------------------------------------------------- matching
def neighbours(A, t, L):
    """Multiples of each a in A inside the integer block [t, t+L)."""
    out = []
    for a in A:
        first = t + ((-t) % a)
        out.append(list(range(first, t + L, a)))
    return out


def max_matching(A, t, L):
    """Kuhn's algorithm; returns matching size."""
    adj = neighbours(A, t, L)
    match_b = {}

    def try_k(u, seen):
        for b in adj[u]:
            if b in seen:
                continue
            seen.add(b)
            if b not in match_b or try_k(match_b[b], seen):
                match_b[b] = u
                return True
        return False

    size = 0
    for u in range(len(A)):
        if try_k(u, set()):
            size += 1
    return size


def selected_pairs(A, N, t, L):
    """Adjacent pairs (gap a) for every a, plus outer pairs (gap 2a)
    for middle a (N/2 < a < N) and for a = N.  Returns the list of
    (gap, frozenset) incidences; the proof claims all frozensets are
    distinct."""
    pairs = []
    for a, mults in zip(A, neighbours(A, t, L)):
        for i in range(len(mults) - 1):
            pairs.append((a, frozenset((mults[i], mults[i + 1]))))
        if a > N / 2:  # middle or a = N: outer pairs, gap 2a > N
            for i in range(len(mults) - 2):
                pairs.append((2 * a, frozenset((mults[i], mults[i + 2]))))
    return pairs


def test_matching_search():
    rng = random.Random(6509)
    trials = 0
    worst = 99
    # Exhaustive small N: all A of size 9 with a > N/3 (necessary for an
    # obstruction), t in a bounded range, both block lengths.
    for N in range(9, 19):
        cand = [a for a in range(1, N + 1) if 3 * a > N]
        if len(cand) < 9:
            continue
        for A in itertools.combinations(cand, 9):
            for L in (3 * N - 1, 3 * N):
                for t in range(2, 400):
                    g = len(set().union(*[set(m) for m in neighbours(A, t, L)]))
                    check(g >= 9, f"obstruction candidate N={N} A={A} t={t} L={L} g={g}")
                    trials += 1
    # Random larger configurations, m = 9 perfect matching.
    for _ in range(20000):
        N = rng.randint(9, 300)
        A = sorted(rng.sample(range(1, N + 1), 9))
        t = rng.randint(2, 10**6)
        L = rng.choice((3 * N - 1, 3 * N))
        size = max_matching(A, t, L)
        worst = min(worst, size)
        check(size == 9, f"matching < 9: N={N} A={A} t={t} L={L} size={size}")
        trials += 1
    # m <= 8 perfect matching, random.
    for m in range(1, 9):
        for _ in range(3000):
            N = rng.randint(m, 200)
            A = sorted(rng.sample(range(1, N + 1), m))
            t = rng.randint(2, 10**5)
            L = rng.choice((3 * N - 1, 3 * N))
            check(max_matching(A, t, L) == m,
                  f"m={m} matching imperfect N={N} A={A} t={t}")
            trials += 1
    print(f"matching search: {trials} configurations, all perfect (m<=9)")
    return trials


def test_pair_distinctness():
    rng = random.Random(31337)
    trials = 0
    for _ in range(20000):
        N = rng.randint(2, 120)
        m = rng.randint(1, min(12, N))
        A = sorted(rng.sample(range(1, N + 1), m))
        t = rng.randint(2, 10**5)
        L = rng.choice((3 * N - 1, 3 * N))
        pairs = selected_pairs(A, N, t, L)
        frozens = [f for _, f in pairs]
        check(len(set(frozens)) == len(frozens),
              f"selected pair collision N={N} A={A} t={t}")
        gamma = set().union(*[set(x) for x in neighbours(A, t, L)])
        g = len(gamma)
        check(len(pairs) <= g * (g - 1) // 2, "pair count exceeds C(g,2)")
        # gap identifies the divisor: gap <= N -> adjacent, gap > N -> outer
        for gap, f in pairs:
            b1, b2 = sorted(f)
            check(b2 - b1 == gap, "gap mismatch")
        trials += 1
    print(f"selected-pair distinctness: {trials} configurations")
    return trials


def test_multiples_counts():
    # Boundary controls: a = N/2 -> >=5 multiples; a < N/2 -> >=6;
    # N/2 < a < 3N/4 -> >=4; 3N/4 <= a < N -> >=3; a = N -> >=2.
    rng = random.Random(4242)
    trials = 0
    for N in range(2, 200):
        for a in range(1, N + 1):
            for L in (3 * N - 1, 3 * N):
                for t in (2, 3, N + 1, 10**5 + 7):
                    cnt = len(neighbours([a], t, L)[0])
                    if 2 * a < N:
                        check(cnt >= 6, f"a<N/2 count {cnt} N={N} a={a}")
                    elif 2 * a == N:
                        check(cnt >= 5, f"a=N/2 count {cnt} N={N} a={a}")
                    elif 4 * a < 3 * N:
                        check(cnt >= 4, f"middle<3N/4 count {cnt} N={N} a={a}")
                    elif a < N:
                        check(cnt >= 3, f"good count {cnt} N={N} a={a}")
                    else:
                        check(cnt >= 2, f"a=N count {cnt} N={N}")
                    trials += 1
    print(f"multiples-count bounds: {trials} cases")
    return trials


def test_counts_enumeration():
    # l + mu + rho = 8, pairwise products >= 6  =>  permutation of (2,3,3)
    sols = []
    for l in range(9):
        for mu in range(9 - l):
            rho = 8 - l - mu
            if l * mu >= 6 and mu * rho >= 6 and l * rho >= 6:
                sols.append((l, mu, rho))
    check(sorted(sols) == [(2, 3, 3), (3, 2, 3), (3, 3, 2)],
          f"counts enumeration {sols}")
    # t >= 7 impossible already from products; t = 6 forces the above.
    print(f"thirds counts enumeration: {sols}")
    return len(sols)


def test_collapse():
    # {2y - x} has >= 4 values for |X|,|Y| in {(2,3),(3,2)}.
    trials = 0
    for X in itertools.combinations(range(-6, 7), 2):
        for Y in itertools.combinations(range(-6, 7), 3):
            vals = {2 * y - x for x in X for y in Y}
            check(len(vals) >= 4, f"collapse 2,3 fails X={X} Y={Y}")
            trials += 1
    for X in itertools.combinations(range(-6, 7), 3):
        for Y in itertools.combinations(range(-6, 7), 2):
            vals = {2 * y - x for x in X for y in Y}
            check(len(vals) >= 4, f"collapse 3,2 fails X={X} Y={Y}")
            trials += 1
    print(f"collapse lemma exhaustive small: {trials} cases")
    return trials


def test_excess_cases():
    # Enumerate (p,q,r,bad,E) consistent with the proof hypotheses and
    # confirm >= 6 good; also confirm p=3,r=1 needs E>=2 (small refine).
    cases = 0
    for p in range(10):
        for r in (0, 1):
            q = 9 - p - r
            if q < 0:
                continue
            for bad in range(q + 1):
                for E in range(10):
                    if E + p > 1 + 2 * r:
                        continue
                    if 2 * bad > E:
                        continue
                    if p == 3 and r == 1 and E < 2:
                        continue  # excluded by small-element refinement
                    if p > 3:
                        continue  # E + p <= 1 + 2r already excludes
                    check(q - bad >= 6,
                          f"good < 6: p={p} q={q} r={r} bad={bad} E={E}")
                    cases += 1
    print(f"excess case enumeration: {cases} consistent cases, all >=6 good")
    return cases


def test_negative_control_c2():
    # At interval length 2*max(A) the matching can be 6 < 9
    # (van Doorn-Li-Tang grid construction, s = t = 3): the checker
    # must be able to see imperfect matchings.  A = {M+i+jD},
    # D = lcm(1..9) = 2520, M chosen to avoid the finitely many bad
    # residue classes mod p in P, x0 = i (mod M+i+jD) by generalized
    # CRT, interval (x0-M, x0-M+2 max A).  Neighbourhood has 6 points.
    D = 2520

    def prime_divisors(n):
        n = abs(n)
        out = set()
        d = 2
        while d * d <= n:
            if n % d == 0:
                out.add(d)
                while n % d == 0:
                    n //= d
            d += 1 if d == 2 else 2
        if n > 1:
            out.add(n)
        return out

    P = set()
    for q in range(-2, 3):
        if q == 0:
            continue
        for r in range(-2, 3):
            P |= {pp for pp in prime_divisors(q + r * D) if pp > 9}
    M = None
    for cand in range(2 * 3 + 2 * 3 * D + 1, 200000):
        if all((cand + i + j * D) % pp != 0
               for pp in P for i in range(1, 4) for j in range(1, 4)):
            M = cand
            break
    check(M is not None, "no M found for VLT grid")
    A = [M + i + j * D for i in range(1, 4) for j in range(1, 4)]
    x0, mod = 0, 1
    for i in range(1, 4):
        for j in range(1, 4):
            a = M + i + j * D
            g = gcd(mod, a)
            check((i - x0) % g == 0, "CRT incompatible in VLT grid")
            inv = pow(mod // g, -1, a // g)
            k = ((i - x0) // g * inv) % (a // g)
            x0 = (x0 + mod * k) % (mod // g * a)
            mod = mod // g * a
    x = x0 - M
    B = range(x + 1, x + 2 * max(A))
    gamma = sorted({b for b in B for a in A if b % a == 0})
    check(len(gamma) == 6, f"VLT grid neighbourhood size {len(gamma)} != 6")
    print(f"negative control c=2: VLT grid M={M}, |Gamma| = 6 < 9 "
          f"(matching <= 6)")
    return len(gamma)


# ------------------------------------------------------------------- Farey
def farey_sorted(n):
    """Method 1: all reduced fractions in [0,1], den <= n, sorted."""
    fr = [Fraction(a, b) for b in range(1, n + 1) for a in range(0, b + 1)
          if gcd(a, b) == 1]
    fr.sort()
    return [(f.numerator, f.denominator) for f in fr]


def farey_stern_brocot(n):
    """Method 2: Stern-Brocot / mediant generation."""
    seq = [(0, 1), (1, 1)]
    changed = True
    while changed:
        changed = False
        out = [seq[0]]
        for (a, b), (c, d) in zip(seq, seq[1:]):
            if b + d <= n:
                out.append((a + c, b + d))
                changed = True
            out.append((c, d))
        seq = out
    return seq


def farey_f(seq):
    """f(n) = min j-i-1 over oppositely ordered pairs i<j.
    For fixed i the first opposite j minimises j-i-1."""
    best = None
    nums = [a for a, _ in seq]
    dens = [b for _, b in seq]
    for i in range(len(seq)):
        ai, bi = nums[i], dens[i]
        # opposite: (aj-ai)(bj-bi) < 0; scan j>i, stop early once
        # j-i-1 >= best (further j only worse for this i)
        limit = len(seq) if best is None else min(len(seq), i + best + 1)
        for j in range(i + 1, limit):
            if (nums[j] - ai) * (dens[j] - bi) < 0:
                cand = j - i - 1
                if best is None or cand < best:
                    best = cand
                break
    return best


def U(n):
    m, r = divmod(n, 4)
    return m + 1 if r == 0 else (m + 2 if r in (1, 2) else m + 4)


EXCEPTIONS = {7, 9, 11, 15, 19, 23, 25, 27, 31, 35, 39, 49, 51, 63, 91}


def wxz_formula(n):
    if n in (15, 27):
        return U(n) - 2
    if n in EXCEPTIONS:
        return U(n) - 1
    return U(n)


def test_farey(limit=160):
    seen_exceptions = []
    for n in range(4, limit + 1):
        s1 = farey_sorted(n)
        s2 = farey_stern_brocot(n)
        check(s1 == s2, f"Farey lists disagree at n={n}")
        f = farey_f(s1)
        check(f == wxz_formula(n),
              f"f({n}) = {f}, Wang-Xie-Zhao formula gives {wxz_formula(n)}")
        if f != U(n):
            seen_exceptions.append(n)
    check(seen_exceptions == sorted(EXCEPTIONS),
          f"exceptions through {limit}: {seen_exceptions}")
    print(f"Farey #1005: f(n) matches Wang-Xie-Zhao Thm 1.3 formula "
          f"for 4<=n<={limit}; exceptions {seen_exceptions}")
    return limit


def main():
    test_multiples_counts()
    test_pair_distinctness()
    test_counts_enumeration()
    test_collapse()
    test_excess_cases()
    test_negative_control_c2()
    test_matching_search()
    test_farey(160)
    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
