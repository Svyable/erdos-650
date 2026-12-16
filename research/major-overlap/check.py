"""Direct integer and half-integer open-window controls."""
from itertools import combinations

count = double = 0
for N in range(3, 56):
    labels = [a for a in range(1, N+1) if 3*a > 2*N]
    for X in range(1, 241):
        # Use twice the start so the window endpoints remain exact.
        rows = {a: {a*i for i in range(X//(2*a)+1, (X+6*N-1)//(2*a)+1)}
                for a in labels}
        touched = set()
        for a, b in combinations(labels, 2):
            count += 1
            common = rows[a] & rows[b]
            if len(common) < 2:
                continue
            double += 1
            x, y = sorted(common)
            assert y-x == 4*a == 3*b
            assert rows[a] == {x+i*a for i in range(5)}
            assert rows[b] == {x+i*b for i in range(4)}
            assert a not in touched and b not in touched
            touched.update((a,b))
assert double > 0
print(f"{count} pairs, including {double} double intersections")
