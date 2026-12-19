"""Per-piece replay time against what each piece holds (G=1 run: file Qj is piece j).

Least squares, no intercept beyond a per-file constant, over the token classes the
checker evaluates. Prints the fitted cost of each class and its share of the total."""
import json, os, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'f3-kernel-trees'))
import split as S

d = json.load(open(sys.argv[1]))
V = S.vertices(d)
d['toks'], fam = S.famify(d['toks'], True)
subs, pieces, root = S.split(d, V)

def counts(t):
    c = dict(file=1, branch=0, farkas=0, fterms=0, cover=0, fams=0, gap=0, gterms=0, ref=0, key=0)
    i = 0
    while i < len(t):
        x = t[i]
        if x == 0: c['branch'] += 1; i += 2
        elif x == 3: c['farkas'] += 1; c['fterms'] += t[i+1]; i += 2 + 2*t[i+1]
        elif x == 7: c['cover'] += 1; c['fams'] += t[i+1]; i += 2 + t[i+1]
        elif x == 4: c['gap'] += 1; c['gterms'] += t[i+4]; i += 5 + 2*t[i+4]
        elif x == 5: c['ref'] += 1; i += 2
        elif x in (1, 2): c['key'] += 1; i += 2 + t[i+1]
        elif x == 6: i += 1
        else: raise ValueError(x)
    return c

times = {}
for line in open(sys.argv[2]):
    m, sec, rss = line.split()
    times[int(os.path.basename(m)[1:])] = float(sec)
cols = ['file', 'branch', 'farkas', 'fterms', 'cover', 'fams', 'gap', 'gterms', 'ref']
X = []; y = []
for j, p in enumerate(pieces):
    if j in times:
        c = counts(p); X.append([c[k] for k in cols]); y.append(times[j])
n = len(cols)
# normal equations with a tiny ridge for stability
A = [[sum(r[a]*r[b] for r in X) + (1e-6 if a == b else 0) for b in range(n)] for a in range(n)]
B = [sum(r[a]*t for r, t in zip(X, y)) for a in range(n)]
for i in range(n):
    p = max(range(i, n), key=lambda r: abs(A[r][i])); A[i], A[p] = A[p], A[i]; B[i], B[p] = B[p], B[i]
    for r in range(n):
        if r != i and A[i][i]:
            f = A[r][i] / A[i][i]; A[r] = [a - f*b for a, b in zip(A[r], A[i])]; B[r] -= f*B[i]
beta = [B[i]/A[i][i] if A[i][i] else 0 for i in range(n)]
tot = sum(y)
res = sum((t - sum(b*v for b, v in zip(beta, r)))**2 for r, t in zip(X, y))
var = sum((t - tot/len(y))**2 for t in y)
print(f'piece regression over {len(y)} files, total {tot:.1f} s, R^2 = {1 - res/var:.3f}')
for k, b in zip(cols, beta):
    s = sum(r[cols.index(k)] for r in X)
    print(f'  {k:7s} count {s:8d}  cost {1000*b:9.3f} ms each  share {100*b*s/tot:6.1f}%')
