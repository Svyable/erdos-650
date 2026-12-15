#!/usr/bin/env python3
"""Simulated annealing for the (3,5,3) packet: maximize matched d-values.
Score = #{d>0 : some succ-feasible E pair and some pred-feasible F pair have
difference d}.  Score 13 <=> packet realizable (choose one pair per d)."""
import random, math, sys, json

def score(W, L, M, R):
    Ls, Ms, Rs = set(L), set(M), set(R)
    dE, dF = {}, {}
    for i, l in enumerate(L):
        for j, m in enumerate(M):
            if m < l:
                t = 2 * m - l
                if t == 0 or t in Rs or (W + t) in Ms:
                    dE.setdefault(l - m, []).append((i, j))
    for j, m in enumerate(M):
        for k, r in enumerate(R):
            if r < m:
                u = 2 * m - r
                if u == W or u in Ls or (u - W) in Ms:
                    dF.setdefault(m - r, []).append((j, k))
    common = sorted(set(dE) & set(dF))
    # secondary: feasible counts capped, to guide search
    sec = min(len(dE), 13) + min(len(dF), 13)
    return len(common), sec, common, dE, dF

def anneal(W, seed, steps=400000):
    rng = random.Random(seed)
    # init respecting r3<m3<l1-ish ordering bias: R low, M mid, L high
    def sample(lo, hi, n):
        return sorted(rng.sample(range(lo, hi), n))
    L = sample(W // 2, W, 3); M = sample(1, W - 1, 5); R = sample(1, W // 2 + 1, 3)
    cur = score(W, L, M, R)
    best = (cur[0], cur[1], list(L), list(M), list(R))
    for step in range(steps):
        T = 0.6 * (1 - step / steps) + 0.02
        seqs = [L, M, R]; si = rng.randrange(3); seq = seqs[si]
        idx = rng.randrange(len(seq)); old = seq[idx]
        if rng.random() < 0.7:
            new = old + rng.choice([-3, -2, -1, 1, 2, 3])
        else:
            new = rng.randrange(1, W)
        if new < 1 or new > W - 1 or new in seq:
            continue
        seq[idx] = new; seq.sort()
        # ordering constraints forced by packet (necessary): m3<l1, r3<m3, m5<l3, m4<l2
        if not (M[2] < L[0] and R[2] < M[2] and M[4] < L[2] and M[3] < L[1]):
            seq.remove(new); seq.append(old); seq.sort(); continue
        nxt = score(W, L, M, R)
        delta = (nxt[0] - cur[0]) * 10 + (nxt[1] - cur[1])
        if delta >= 0 or rng.random() < math.exp(delta / (10 * T)):
            cur = nxt
            if (cur[0], cur[1]) > (best[0], best[1]):
                best = (cur[0], cur[1], list(L), list(M), list(R))
                print(json.dumps({"W": W, "seed": seed, "step": step,
                                  "matched": best[0], "sec": best[1],
                                  "L": best[2], "M": best[3], "R": best[4]}), flush=True)
                if best[0] == 13:
                    return best
        else:
            seq.remove(new); seq.append(old); seq.sort()
    return best

if __name__ == "__main__":
    Ws = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [24, 30, 36, 48]
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    steps = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    for W in Ws:
        for sd in range(seeds):
            b = anneal(W, 1000 * W + sd, steps)
            print("FINAL", W, sd, b[0], b[1], b[2], b[3], b[4], flush=True)
            if b[0] == 13:
                sc, sec, common, dE, dF = score(W, b[2], b[3], b[4])
                pkt = {"W": W, "L": b[2], "M": b[3], "R": b[4],
                       "E": [list(dE[d][0]) for d in common],
                       "F": [list(dF[d][0]) for d in common]}
                print("PACKET", json.dumps(pkt), flush=True)
                sys.exit(0)
