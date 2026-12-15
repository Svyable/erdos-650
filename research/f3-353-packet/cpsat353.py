#!/usr/bin/env python3
"""CP-SAT exact search for aligned (3,5,3) packet. See search353.py docstring
for packet definition. Modes:
  exact Wlo Whi secs   : |E|=|F|=13 feasibility per W
  maxk  W secs         : maximize k=|E|=|F| (distinct d, equal d-sets, closure)
  variant flags via env: NOSUCC=1, NOGAPEQ=1, SATURATED=1
"""
import sys, os, json, itertools, time
sys.path.insert(0, os.path.expanduser("~/workspace/erdos650-353/.pylibs"))
sys.path.insert(0, "/tmp/pylibs")
from ortools.sat.python import cp_model

NOSUCC = os.environ.get("NOSUCC") == "1"
NOGAPEQ = os.environ.get("NOGAPEQ") == "1"
SATURATED = os.environ.get("SATURATED") == "1"


def build(W, k=None):
    md = cp_model.CpModel()
    l = [md.NewIntVar(1, W - 1, f"l{i}") for i in range(3)]
    m = [md.NewIntVar(1, W - 1, f"m{j}") for j in range(5)]
    r = [md.NewIntVar(1, W - 1, f"r{k_}") for k_ in range(3)]
    for seq in (l, m, r):
        for a, b in zip(seq, seq[1:]):
            md.Add(a < b)
    md.Add(l[0] + r[2] <= W)  # reflection symmetry break
    # forced order consequences (valid for k>=11; harmless pruning for k=13,
    # only add when k is None or k>=11)
    if k is None or k >= 11:
        md.Add(m[2] < l[0]); md.Add(r[2] < m[2])
        md.Add(m[4] < l[2]); md.Add(m[3] < l[1]); md.Add(r[1] < m[3])
    E = {(i, j): md.NewBoolVar(f"E{i}_{j}") for i in range(3) for j in range(5)}
    F = {(j, kk): md.NewBoolVar(f"F{j}_{kk}") for j in range(5) for kk in range(3)}
    if k is not None:
        md.Add(sum(E.values()) == k)
        md.Add(sum(F.values()) == k)
    else:
        md.Add(sum(E.values()) == sum(F.values()))
    dE = {}
    for i in range(3):
        for j in range(5):
            v = md.NewIntVar(-W, W, f"dE{i}_{j}")
            md.Add(v == l[i] - m[j]); dE[i, j] = v
            md.Add(v >= 1).OnlyEnforceIf(E[i, j])
            if not NOSUCC:
                opts = []
                t = 2 * m[j] - l[i]
                for idx, expr in enumerate([t == 0] + [t == r[kk] for kk in range(3)]
                                           + [W + 2 * m[j] - l[i] == m[jj] for jj in range(5)]):
                    b = md.NewBoolVar(f"s{i}_{j}_{idx}")
                    md.Add(expr).OnlyEnforceIf(b)
                    opts.append(b)
                md.Add(sum(opts) >= 1).OnlyEnforceIf(E[i, j])
    dF = {}
    for j in range(5):
        for kk in range(3):
            v = md.NewIntVar(-W, W, f"dF{j}_{kk}")
            md.Add(v == m[j] - r[kk]); dF[j, kk] = v
            md.Add(v >= 1).OnlyEnforceIf(F[j, kk])
            if not NOSUCC:
                opts = []
                u = 2 * m[j] - r[kk]
                for idx, expr in enumerate([u == W] + [u == l[i] for i in range(3)]
                                           + [u - W == m[jj] for jj in range(5)]):
                    b = md.NewBoolVar(f"p{j}_{kk}_{idx}")
                    md.Add(expr).OnlyEnforceIf(b)
                    opts.append(b)
                md.Add(sum(opts) >= 1).OnlyEnforceIf(F[j, kk])
    for a, b in itertools.combinations(E, 2):
        md.Add(dE[a] != dE[b]).OnlyEnforceIf([E[a], E[b]])
    for a, b in itertools.combinations(F, 2):
        md.Add(dF[a] != dF[b]).OnlyEnforceIf([F[a], F[b]])
    if not NOGAPEQ:
        match = {}
        for a in E:
            for b in F:
                mb = md.NewBoolVar(f"M{a}_{b}")
                md.AddImplication(mb, E[a]); md.AddImplication(mb, F[b])
                md.Add(dE[a] == dF[b]).OnlyEnforceIf(mb)
                match[a, b] = mb
        for a in E:
            md.Add(sum(match[a, b] for b in F) >= 1).OnlyEnforceIf(E[a])
        for b in F:
            md.Add(sum(match[a, b] for a in E) >= 1).OnlyEnforceIf(F[b])
    if SATURATED:
        for a in E:
            for b in E:
                if a != b:
                    md.Add(dE[a] != dE[b]).OnlyEnforceIf([E[b], E[a].Not()])
                    # only when a-pair positive: dE[a]>=1 enforced via bool
                    # (handled by requiring dE[a]!=dE[b] or dE[a]<1:)
        # note: above is stronger than needed if dE[a]<1 equals some dE[b]>=1
        # impossible since dE[b]>=1 when E[b]; equality would imply dE[a]>=1.
        for a in F:
            for b in F:
                if a != b:
                    md.Add(dF[a] != dF[b]).OnlyEnforceIf([F[b], F[a].Not()])
    return md, l, m, r, E, F


def run(W, k, secs):
    md, l, m, r, E, F = build(W, k)
    if k is None:
        md.Maximize(sum(E.values()))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = secs
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    st = solver.Solve(md)
    out = {"W": W, "k": k, "status": solver.StatusName(st),
           "secs": round(time.time() - t0, 2),
           "nosucc": NOSUCC, "nogapeq": NOGAPEQ, "saturated": SATURATED}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out["L"] = [solver.Value(v) for v in l]
        out["M"] = [solver.Value(v) for v in m]
        out["R"] = [solver.Value(v) for v in r]
        out["E"] = [list(a) for a in E if solver.Value(E[a])]
        out["F"] = [list(b) for b in F if solver.Value(F[b])]
        out["kfound"] = len(out["E"])
    print(json.dumps(out), flush=True)
    return out


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "exact":
        wlo, whi, secs = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
        kk = int(sys.argv[5]) if len(sys.argv) > 5 else 13
        for W in range(wlo, whi + 1):
            out = run(W, kk, secs)
            if out["status"] in ("OPTIMAL", "FEASIBLE"):
                break
    elif mode == "maxk":
        for W in [int(x) for x in sys.argv[2].split(",")]:
            run(W, None, float(sys.argv[3]))
