"""Count cut-capacity profiles. This does not certify coverage."""
from itertools import product

def counts(n):
    passed = [0, 0]
    total = 0
    for left, middle, aligned in product(range(1, n), range(1, n), range(2)):
        right = n - left - middle
        if right <= 0:
            continue
        total += 1
        q = n + 1 - aligned
        if q <= min(left * (middle - aligned), middle * right):
            passed[aligned] += 1
    return total, *passed

rows = [counts(n) for n in range(3, 16)]
for n, row in enumerate(rows, 3):
    print(n, *row)
if tuple(map(sum, zip(*rows))) != (910, 76, 65) or rows[-1] != (182, 25, 23):
    raise SystemExit("profile count mismatch")
