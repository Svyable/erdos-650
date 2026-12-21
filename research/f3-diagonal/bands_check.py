"""Recover each hit list from the strict window, independently of Run."""
from collections import Counter

counts = Counter()
for W in range(2, 121):
    for d in range(1, W):
        for x in range(1, d+1):
            hits = list(range(x, W, d))
            m = len(hits)
            if m < 3:
                continue
            counts["rows"] += 1
            for i, y in enumerate(hits):
                assert i*W < m*y < (i+1)*W
            assert sum(m*y >= 3*W for y in hits) == m-3
            for k, h, r in [(3,3,1),(4,4,1),(5,6,2),(6,8,2),(7,10,3),(8,12,3)]:
                if k <= m <= h:
                    assert h <= k*r and h*(r+1) <= k*(r+r)
                    a,b,c = hits[0],hits[r],hits[2*r]
                    assert k*a < W < k*b < (r+1)*W < k*c < (2*r+1)*W
                    assert a+c == 2*b and c-a == 2*r*d
                    counts[k,h] += 1
# For k=5, h=7, r=2, the right hit can land exactly on the second cut.
assert any(len(range(x, W, d)) == 7 and 5*(x+4*d) <= 3*W
           for W in range(2,121) for d in range(1,W) for x in range(1,d+1))
# Closing the upper endpoint can put the last mark on the forbidden boundary.
assert list(range(3, 13, 3)) == [3,6,9,12]
print(counts)

windows = 0
for N in range(1,41):
    for X in range(1,121):
        for d in range(1,N+1):
            hits = [y for y in range(1,3*N) if (X+y)%d == 0]
            assert len(hits) == (X+3*N-1)//d - X//d
            assert hits[0] == d - X%d
            windows += 1
print(windows, "strict common-origin counts")
