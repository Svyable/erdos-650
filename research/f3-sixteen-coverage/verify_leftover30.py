"""Exact replay of the 30 sixteen-label families that survive the pairwise
filters and the equal-step cut (search in RowCertificates notes).

Each family comes with integer multipliers proposed by a solver. This script
trusts no solver: it rebuilds every constraint from the profile and the rows,
and checks in Python integers that the weighted sum has zero coefficient on
every mark and on N, that inequality weights are nonnegative, and that some
strict inequality has positive weight. That is a Motzkin certificate: no real
(hence no integer) marks satisfy the frame and the rows.

Frame used (as in PacketSixteen.Frame / Realizes): 0 < x0, increasing marks,
x[n-1] < 3N, x[L-1] <= N < x[L], x[H-1] <= 2N < x[H], each step <= N; strict
profiles add x[L-1] = N, x[H-1] = 2N and step < N. Step distinctness and the
outer marks are not used. This settles these 30 families only, not coverage.
"""
import json, sys

def constraints(n, L, H, s, fam):
    V = n + 1; NI = n
    def vec(d):
        v = [0] * V
        for k, c in d.items(): v[k] += c
        return v
    C = [('x0>0', '<', vec({0: -1})), ('x[n-1]<3N', '<', vec({n-1: 1, NI: -3}))]
    for i in range(n - 1): C.append((f'x{i}<x{i+1}', '<', vec({i: 1, i+1: -1})))
    C += [('x[L-1]<=N', '<=', vec({L-1: 1, NI: -1})), ('N<x[L]', '<', vec({NI: 1, L: -1})),
          ('x[H-1]<=2N', '<=', vec({H-1: 1, NI: -2})), ('2N<x[H]', '<', vec({NI: 2, H: -1}))]
    if s: C += [('x[L-1]=N', '=', vec({L-1: 1, NI: -1})), ('x[H-1]=2N', '=', vec({H-1: 1, NI: -2}))]
    for r, p in enumerate(fam):
        a = {p[1]: 1, p[0]: -1}
        for k in range(1, len(p) - 1):
            d = {p[k+1]: 1, p[k]: -1}
            for kk, c in a.items(): d[kk] = d.get(kk, 0) - c
            C.append((f'row{r}.eq{k}', '=', vec(d)))
        C.append((f'row{r}.step<=N', '<=', vec({p[1]: 1, p[0]: -1, NI: -1})))
        if s: C.append((f'row{r}.step<N', '<', vec({p[1]: 1, p[0]: -1, NI: -1})))
    return C, V

def check(entry):
    n, L, H, s = entry['profile']; fam = entry['family']
    C, V = constraints(n, L, H, s, fam)
    kinds = {nm: k for nm, k, _ in C}
    mult = entry['multipliers']
    if any(nm not in kinds for nm in mult): return False
    lam = [mult.get(nm, 0) for nm, _, _ in C]
    if any(isinstance(l, bool) or not isinstance(l, int) for l in lam): return False
    if any(l < 0 for l, (_, k, _) in zip(lam, C) if k != '='): return False
    if any(sum(l * v[j] for l, (_, _, v) in zip(lam, C)) != 0 for j in range(V)): return False
    return sum(l for l, (_, k, _) in zip(lam, C) if k == '<') > 0

data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'leftover30_certificates.json'))
ok = [check(e) for e in data]
print(sum(ok), 'of', len(ok), 'families refuted by checked integer certificates')
sys.exit(0 if all(ok) and len(ok) == 30 else 1)
