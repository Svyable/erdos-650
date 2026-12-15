"""Independent finite tests. Doubled endpoints include half-integers exactly."""
from random import Random


def require(ok, data):
    if not ok:
        raise ValueError(data)


def cell(n, c, a):
    r = c % a
    if r:
        return r, a-r
    if a*2 >= n:
        return a, a
    return (2*a, a) if (c//a) % 3 == 1 else (a, 2*a)


def match(n, start, labels):
    owner = {}

    def augment(a, seen):
        for z in range(start//2 + 1, (start+6*n+1)//2):
            if z % a or z in seen:
                continue
            seen.add(z)
            if z not in owner or augment(owner[z], seen):
                owner[z] = a
                return True
        return False

    for a in labels:
        require(augment(a, set()), (n, start, labels))
    require(sorted(owner.values()) == sorted(labels), owner)
    require(all(start < 2*z < start+6*n and z % a == 0 for z, a in owner.items()), owner)


# Always choosing (a,2a) collides with ordinary label 3 at an aligned cut.
require(cell(4, 16, 3) == (1, 2) and cell(4, 16, 1) == (2, 1), "orientation")
require(cell(4, 15, 1) == (1, 2) and cell(4, 16, 2) == (2, 2), "boundary")
require([z for z in range(3, 8) if z % 2 == 0] == [4, 6], "open endpoints")
cuts = matches = 0
for n in range(1, 41):
    for c in range(-6*n, 20*n+1):
        pairs = set()
        for a in range(1, n):
            u, v = cell(n, c, a)
            require(0 < u < n and 0 < v < n and (c-u) % a == (c+v) % a == 0,
                    (n, c, a, u, v))
            pairs.add((c-u, c+v))
        require(len(pairs) == n-1, (n, c))
        cuts += 1
rng = Random(65012)
for n in range(1, 49):
    for start in range(2, 12*n+2):
        labels = rng.sample(range(1, n+1), min(12, n))
        match(n, start, labels)
        matches += 1
print("PASS", cuts, "cuts and", matches, "matching instances")
