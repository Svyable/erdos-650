"""Independent brute-force replay of the periodicity mechanism."""
import itertools
import math

def hits(A, r, W, n):
    cand = list(range(n + 1, n + W))
    for a in itertools.permutations(A, r):
        for b in itertools.permutations(cand, r):
            if all(x % y == 0 for x, y in zip(b, a)):
                return True
    return False

cases = [
    ([2], 1, 3), ([2], 1, 2), ([2, 3], 2, 6),
    ([2, 3, 5], 3, 9), ([3, 4], 2, 8), ([1, 7], 2, 7),
]
for A, r, W in cases:
    L = math.lcm(*A)
    for n in range(4 * L + 5):
        if hits(A, r, W, n) != hits(A, r, W, n % L):
            raise SystemExit(f"periodicity failed A={A} r={r} W={W} n={n} L={L}")
# Controls mirroring the Lean file.
if not hits([2], 1, 3, 1):
    raise SystemExit("positive control failed")
if hits([2], 1, 2, 0):
    raise SystemExit("falsifier control failed")
print("PASS: periodicity replay + positive/falsifier controls")
