#!/usr/bin/env python3
"""Independent falsifiers for the numeric four-middle frontier.

This is an independent arithmetic regression, not a substitute for the Lean proof
or an enumerator of actual Hall-deficient windows.
"""
from itertools import product


def necessary(n: int, middle: int, s: int, labels: int | None = None) -> bool:
    if labels is None:
        labels = n
    return 2 * (s - 1) ** 2 + 2 * labels <= middle * (n - middle)


def verify() -> None:
    # For any band profile with n <= 15, five middle terms are impossible.
    for n in range(16):
        for middle in range(n + 1):
            for s in range(5, 18):
                if necessary(n, middle, s):
                    raise RuntimeError(f"incorrect five-middle budget: {n,middle,s}")
    # The four-middle branch lives only at n = 14 and n = 15,
    # in exactly these middle-band width ranges.
    survivors = {
        n: [m for m in range(n + 1) if necessary(n, m, 4)]
        for n in range(16)
    }
    expected = {n: [] for n in range(16)}
    expected[14] = [6, 7, 8]
    expected[15] = [5, 6, 7, 8, 9, 10]
    if survivors != expected:
        raise RuntimeError(("four-middle table differs", survivors))
    # At 16 active labels, the symmetric (5,5,5) profile has zero slack.
    if 2 * 3**2 + 2 * 16 != 5 * (5 + 5):
        raise RuntimeError("symmetric saturation lost")
    if 2 * 4**2 + 2 * 16 <= 5 * (5 + 5):
        raise RuntimeError("five middle multiples falsely accepted")
    # Every feasible three-band count satisfying BOTH cut bounds,
    # y >= 4, y <= x+1 and y <= z+1 has x,y,z=(3,4,3).
    candidates = []
    for x, y, z in product(range(12), range(4, 12), range(12)):
        if y <= x + 1 and y <= z + 1 and x*y+16 <= 25+x and y*z+16 <= 25+x:
            candidates.append((x, y, z))
    if candidates != [(3, 4, 3)]:
        raise RuntimeError(("symmetric rigidity falsified", candidates))
    print("PASS: 5-middle impossible through 15 marks")
    print("PASS: 4-middle widths n=14: 6..8; n=15: 5..10")
    print("PASS: sixteen-label symmetric 5/5/5 saturation uniquely x=3,y=4,z=3")


if __name__ == "__main__":
    verify()
