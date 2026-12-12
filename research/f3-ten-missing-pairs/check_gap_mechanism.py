#!/usr/bin/env python3
"""Exact finite falsification suite for the open-3N missing-pair mechanism.

This is a finite regression check, not a replacement for the Lean theorems.
All arithmetic below is integer arithmetic. The target theorem quantifies over
all positive N and all real x >= 1; the local lemmas work for integer x.
"""
import json

def potential(n, u, v):
    d = v - u
    if not 0 < d <= 2 * n:
        return False
    if d <= n:
        return u % d == 0
    return d % 2 == 0 and u % (d // 2) == 0

def slots(n, x, a):
    f = a * (x // a + 1)
    if a == n:
        return [(0, 1)]
    if 2 * a < n:
        return [(i, 1) for i in range(5)]
    if 2 * a == n:
        return [(i, 1) for i in range(4)]
    good = a < n and n < 2 * a and x + 3 * n <= f + 3 * a
    return [(0, 1), (1, 1), (0, 2)] if good else [
        (0, 1), (1, 1), (0, 2), (2, 1), (1, 2)]

def four_missing(n, x, a):
    assert 0 < 2 * a < n
    k = x // a + 1
    j2 = [j for j in (k, k + 1, k + 2, k + 3) if j % 2]
    j3 = [j for j in (k, k + 1, k + 2) if j % 3]
    return [(j * a, (j + 2) * a) for j in j2] + [
        (j * a, (j + 3) * a) for j in j3]


def half_missing(n, x, a):
    assert 0 < a and 2 * a == n
    k = x // a + 1
    j = next(j for j in (k, k + 1) if j % 3)
    return j * a, (j + 3) * a

def main():
    small_cases = half_cases = slot_checks = 0
    for n in range(1, 101):
        for x in range(-10, 3 * n + 1):
            selected = {}
            for a in range(1, n + 1):
                f = a * (x // a + 1)
                for i, width in slots(n, x, a):
                    u, v = f + i * a, f + (i + width) * a
                    assert x < u < v < x + 3 * n, (n, x, a, i, width)
                    assert u % a == v % a == 0
                    assert potential(n, u, v)
                    assert (u, v) not in selected, (n, x, a, selected.get((u, v)))
                    selected[u, v] = a
                    slot_checks += 1
                if 2 * a < n:
                    missing = four_missing(n, x, a)
                    assert len(set(missing)) == 4
                    for u, v in missing:
                        assert x < u < v < x + 3 * n
                        assert u % a == v % a == 0
                        assert not potential(n, u, v), (n, x, a, u, v)
                    small_cases += 1
                elif 2 * a == n:
                    u, v = half_missing(n, x, a)
                    assert x < u < v < x + 3 * n
                    assert n < 2 * (v - u)
                    assert not potential(n, u, v)
                    half_cases += 1

    # Negative controls and perturbation pairs test the exact hypotheses.
    assert not potential(4, 1, 3) and potential(4, 2, 4)  # parity
    assert not potential(6, 1, 4) and potential(6, 3, 6)  # residue mod 3
    assert not potential(2, 1, 3) and potential(1, 1, 3)  # gap <= N matters
    # At a=N/2 the sixth multiple can be the excluded upper endpoint.
    n, x, a = 2, 0, 1
    assert a * (x // a + 1) + 5 * a == x + 3 * n
    # Permitting width two below its strict threshold destroys label injection.
    n, x = 2, 1
    synthetic_a1 = (2, 4)  # a=1, first=2, forbidden width-two slot
    genuine_a2 = (2, 4)    # a=2, first=2, selected width-one slot
    assert synthetic_a1 == genuine_a2

    # Check the compressed Potential decision against its defining existential.
    for n in range(1, 16):
        for u in range(-10, 31):
            for v in range(u + 1, u + 2 * n + 3):
                direct = any(u % b == 0 and (
                    v - u == b or (v - u == 2 * b and n < 2 * b)
                ) for b in range(1, n + 1))
                assert potential(n, u, v) == direct, (n, u, v)

    assert (small_cases, half_cases, slot_checks) == (523075, 8200, 4992170)
    print(json.dumps({
        "small_divisor_four_missing_cases": small_cases,
        "half_divisor_long_missing_cases": half_cases,
        "slot_to_potential_and_injectivity_checks": slot_checks,
        "negative_controls": 5,
        "range": "1<=N<=100; -10<=x<=3N; 1<=a<=N",
        "potential_definition_crosscheck": "1<=N<=15; -10<=u<=30; u<v<=u+2N+2",
        "arithmetic": "exact integers",
        "status": "PASS",
    }, indent=2))

if __name__ == "__main__":
    main()
