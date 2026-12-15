"""Check the orbit witness against a larger relaxation on Eriksson's 67 flats.

Usage: python3 scan_seven.py /path/to/cert_c3b_1002539_550576.json
Pure standard library. The integer row reduction below is independent of
the donor verifier. The coupling, flats and their orbit assignments are
taken from the pinned Eriksson data. This checks necessary conditions only.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys

PRIMAL = [0, 6606912, 6606912, 6606912, 12030468, 12426192, 13213824, 17060208,
          11431962, 13213824, 16065978, 17849748, 13213824, 13213824, 17454024,
          13213824, 15869070, 18341064, 21694224, 20504994, 16553328, 19031196,
          21095718, 17060208, 21694224, 25047384, 22982862, 21292626, 18496633,
          11917404, 17340960, 19228104, 9459066, 15276438, 9262158, 14544967,
          15194502, 10847112, 15974352, 9367440, 21694224]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def lattice(rows):
    """Integer row lattice, pivoting by Euclidean elimination."""
    a = [list(v) for v in rows]
    p = 0
    for j in range(5):
        if p == len(a):
            break
        for i in range(p+1, len(a)):
            while a[i][j]:
                q = a[p][j] // a[i][j]
                a[p], a[i] = a[i], [x-q*y for x,y in zip(a[p], a[i])]
        if not a[p][j]:
            continue
        if a[p][j] < 0:
            a[p] = [-x for x in a[p]]
        for i in range(p):
            q = a[i][j] // a[p][j]
            a[i] = [x-q*y for x,y in zip(a[i], a[p])]
        p += 1
    return tuple(map(tuple, a[:p]))


def scan(path):
    data = Path(path).read_bytes()
    require(sha256(data).hexdigest() ==
            '108875b95baae756cd4a09d5ef12736f9f20f7d90ed820994a672ed7cccb571c',
            'expected the pinned Eriksson certificate')
    bundle = json.loads(data)
    flats = list(map(lattice, bundle['flats']))
    F = range(len(flats))
    index = {f:i for i,f in enumerate(flats)}
    H = [PRIMAL[i] for i in bundle['flat_orbit']]
    vertices = [(tuple(x),tuple(a-b for a,b in zip(x,y))) for x,y in bundle['vertices']]

    def close(f):
        while True:
            for x,d in vertices:
                if lattice(f+(d,)) == f:
                    larger = lattice(f+(x,))
                    if larger != f:
                        f = larger
                        break
            else:
                return f

    J = [[index.get(close(lattice(f+g))) for g in flats] for f in flats]
    counts = Counter()
    for i,j in combinations(F,2):
        u = J[i][j]
        if u is None:
            continue
        if u in (i,j):
            require(max(H[i],H[j]) <= H[u], ('monotonicity',i,j))
            counts['mono'] += 1
        else:
            for k in F:
                if J[i][k] == i and J[j][k] == j:
                    require(H[i]+H[j] >= H[k]+H[u], ('Shannon',i,j,k,u))
                    counts['sub'] += 1
    for row in bundle['eq_rows']:
        _,_,i,j,k,l = row['meta']
        require(H[i]+H[j] == H[k]+H[l], ('CI',i,j,k,l))

    def cmi(a,b,z):
        i,j = J[a][z],J[b][z]
        if i is None or j is None or J[i][b] is None:
            return None
        v = H[i]+H[j]-H[z]-H[J[i][b]]
        require(v >= 0, ('CMI',a,b,z))
        return v

    T = [[[cmi(a,b,z) for z in F] for b in F] for a in F]
    # Condition on w by considering only flats above w. For nonnegative
    # Ingleton score both families already follow from Shannon.
    for w in F:
        above = [i for i in F if J[i][w] == i]
        for a in above:
            for b in above:
                U = T[a][b]
                if not U[w]:
                    continue
                options = [i for i in above if U[i] is not None and U[i] < U[w]]
                for c in options:
                    for d in options:
                        if T[c][d][w] is None:
                            continue
                        ing = U[c]+U[d]+T[c][d][w]-U[w]
                        if ing >= 0:
                            continue
                        counts['negative Ingleton'] += 1
                        for z in above:
                            p,q,h = T[a][z][b],T[b][z][a],U[z]
                            r,s = T[a][c][b],T[b][c][a]
                            for tag,A,B,C,D,E in [('M',r,U[c],p,h,q),('C',r,s,p,q,h)]:
                                if None in (A,B,C,D,E):
                                    continue
                                # E + k*linear + k*(k-1)*quad/2 for all k>=1.
                                quad,linear = A+B,ing+C+D
                                require(quad or linear >= 0, ('unbounded',tag,a,b,c,d,z,w))
                                k = max(1, (-linear+quad-1)//quad) if quad else 1
                                require(2*(E+k*linear)+k*(k-1)*quad >= 0,
                                        (tag,a,b,c,d,z,w,k))
                                counts[tag + (' conditioned' if w else '')] += 1
    print(dict(counts))


if __name__ == '__main__':
    scan(sys.argv[1])
