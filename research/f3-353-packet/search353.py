#!/usr/bin/env python3
"""Erdos650 aligned (3,5,3) fourteen-label residual: abstract packet search.

Packet (task spec): strips width W (=N), strict offsets
  L={l1<l2<l3}, M={m1<...<m5}, R={r1<r2<r3} in [1,W-1]
  (actual positions L, W+M, 2W+R; boundary anchors W, 2W).
E subset LxM, F subset MxR, |E|=|F|=13.
Edge gap = label in S, |S|=13, labels below W:
  E gap W+m_j-l_i in [1,W-1]  <=>  m_j<l_i,  d:=l_i-m_j>0, gap=W-d
  F gap W+r_k-m_j in [1,W-1]  <=>  r_k<m_j,  d:=m_j-r_k>0, gap=W-d
E gaps distinct, F gaps distinct, gap sets equal <=> d-sets equal (size 13).
Successor: (x,y) in E => 2y-x in M u R u {W,2W}
  2(W+m)-l = 2W+(2m-l):  2m-l=0 (anchor 2W) | 2m-l in R | W+2m-l in M
Predecessor: (y,z) in F => 2y-z in L u M u {W,2W}
  2(W+m)-(2W+r) = 2m-r:  2m-r=W (anchor) | 2m-r in L | 2m-r-W in M

Variants:
  base       : task packet exactly.
  saturated  : + any non-edge pair with positive d has d not in the d-set
               (E,F = ALL pairs whose gap lies in S).
  nosucc     : drop succ/pred closure (control).
  nogapeq    : drop gap-set equality (control; distinctness kept).
"""
import sys, json, itertools, time
sys.path.insert(0, "/tmp/pylibs")
import z3


def solve(W, variant="base", timeout_ms=120000, extra=None):
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    l = [z3.Int(f"l{i}") for i in range(3)]
    m = [z3.Int(f"m{j}") for j in range(5)]
    r = [z3.Int(f"r{k}") for k in range(3)]
    for v in l + m + r:
        s.add(v >= 1, v <= W - 1)
    for seq in (l, m, r):
        for a, b in zip(seq, seq[1:]):
            s.add(a < b)
    # reflection symmetry break: l1 + r3 <= W
    s.add(l[0] + r[2] <= W)
    E = [[z3.Bool(f"E{i}_{j}") for j in range(5)] for i in range(3)]
    F = [[z3.Bool(f"F{j}_{k}") for k in range(3)] for j in range(5)]
    s.add(z3.Sum([z3.If(E[i][j], 1, 0) for i in range(3) for j in range(5)]) == 13)
    s.add(z3.Sum([z3.If(F[j][k], 1, 0) for j in range(5) for k in range(3)]) == 13)
    for i in range(3):
        for j in range(5):
            s.add(z3.Implies(E[i][j], m[j] < l[i]))
            if variant != "nosucc":
                s.add(z3.Implies(E[i][j], z3.Or(
                    [2 * m[j] - l[i] == 0]
                    + [2 * m[j] - l[i] == r[k] for k in range(3)]
                    + [W + 2 * m[j] - l[i] == m[jj] for jj in range(5)])))
    for j in range(5):
        for k in range(3):
            s.add(z3.Implies(F[j][k], r[k] < m[j]))
            if variant != "nosucc":
                s.add(z3.Implies(F[j][k], z3.Or(
                    [2 * m[j] - r[k] == W]
                    + [2 * m[j] - r[k] == l[i] for i in range(3)]
                    + [2 * m[j] - r[k] - W == m[jj] for jj in range(5)])))
    # distinct d within E and within F
    epairs = [(i, j) for i in range(3) for j in range(5)]
    fpairs = [(j, k) for j in range(5) for k in range(3)]
    for (i, j), (i2, j2) in itertools.combinations(epairs, 2):
        s.add(z3.Implies(z3.And(E[i][j], E[i2][j2]),
                         l[i] - m[j] != l[i2] - m[j2]))
    for (j, k), (j2, k2) in itertools.combinations(fpairs, 2):
        s.add(z3.Implies(z3.And(F[j][k], F[j2][k2]),
                         m[j] - r[k] != m[j2] - r[k2]))
    if variant != "nogapeq":
        for i, j in epairs:
            s.add(z3.Implies(E[i][j], z3.Or(
                [z3.And(F[jj][k], m[jj] - r[k] == l[i] - m[j])
                 for jj, k in fpairs])))
        for j, k in fpairs:
            s.add(z3.Implies(F[j][k], z3.Or(
                [z3.And(E[i][jj], l[i] - m[jj] == m[j] - r[k])
                 for i, jj in epairs])))
    if variant == "saturated":
        for i, j in epairs:
            for i2, j2 in epairs:
                if (i, j) != (i2, j2):
                    s.add(z3.Implies(z3.And(z3.Not(E[i][j]), E[i2][j2], m[j] < l[i]),
                                     l[i] - m[j] != l[i2] - m[j2]))
        for j, k in fpairs:
            for j2, k2 in fpairs:
                if (j, k) != (j2, k2):
                    s.add(z3.Implies(z3.And(z3.Not(F[j][k]), F[j2][k2], r[k] < m[j]),
                                     m[j] - r[k] != m[j2] - r[k2]))
    if extra:
        extra(s, l, m, r, E, F)
    t0 = time.time()
    res = s.check()
    dt = time.time() - t0
    out = {"W": W, "variant": variant, "result": str(res), "secs": round(dt, 2)}
    if res == z3.sat:
        mod = s.model()
        out["L"] = [mod.eval(v).as_long() for v in l]
        out["M"] = [mod.eval(v).as_long() for v in m]
        out["R"] = [mod.eval(v).as_long() for v in r]
        out["E"] = [[i, j] for i, j in epairs if z3.is_true(mod.eval(E[i][j]))]
        out["F"] = [[j, k] for j, k in fpairs if z3.is_true(mod.eval(F[j][k]))]
    return out


def verify(pkt):
    """Independent plain-python verification of a packet dict."""
    W, L, M, R = pkt["W"], pkt["L"], pkt["M"], pkt["R"]
    E = [tuple(e) for e in pkt["E"]]
    F = [tuple(f) for f in pkt["F"]]
    assert len(L) == 3 and len(M) == 5 and len(R) == 3
    for seq in (L, M, R):
        assert all(1 <= v <= W - 1 for v in seq) and seq == sorted(set(seq))
    assert len(E) == 13 and len(set(E)) == 13
    assert len(F) == 13 and len(set(F)) == 13
    dE, dF = [], []
    for i, j in E:
        assert M[j] < L[i], ("E order", i, j)
        dE.append(L[i] - M[j])
        succ = 2 * (W + M[j]) - L[i]
        assert succ in [W + v for v in M] + [2 * W + v for v in R] + [W, 2 * W], \
            ("succ", i, j, succ)
    for j, k in F:
        assert R[k] < M[j], ("F order", j, k)
        dF.append(M[j] - R[k])
        pred = 2 * (W + M[j]) - (2 * W + R[k])
        assert pred in L + [W + v for v in M] + [W, 2 * W], ("pred", j, k, pred)
    assert len(set(dE)) == 13 and len(set(dF)) == 13
    assert set(dE) == set(dF), (sorted(dE), sorted(dF))
    return {"dset": sorted(dE), "S_gaps": sorted(W - d for d in dE),
            "degL": [sum(1 for i, _ in E if i == t) for t in range(3)],
            "degM_E": [sum(1 for _, j in E if j == t) for t in range(5)],
            "degM_F": [sum(1 for j, _ in F if j == t) for t in range(5)],
            "degR": [sum(1 for _, k in F if k == t) for t in range(3)]}


if __name__ == "__main__":
    variant = sys.argv[1] if len(sys.argv) > 1 else "base"
    wlo = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    whi = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    tmo = int(sys.argv[4]) if len(sys.argv) > 4 else 120000
    for W in range(wlo, whi + 1):
        out = solve(W, variant, tmo)
        print(json.dumps(out), flush=True)
        if out["result"] == "sat":
            print("VERIFY", json.dumps(verify(out)), flush=True)
            break
