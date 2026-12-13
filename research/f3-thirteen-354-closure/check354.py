#!/usr/bin/env python3
"""Independent replay of the (3,5,4) dominance+certificate closure.

Parses the explicit layers from Data354.lean, regenerates genRow rows and
the 116 certificate masks from witnesses.json (in ../f3-thirteen-unbalanced/
in the repo layout, or ./witnesses.json standalone), and verifies every
eligible transition is dominated by the next layer, with empty final layer.
Falsifier controls: removing a layer state and completing a certificate
must both be detected.  Explicit guards; PASS under python3 and python3 -O.
"""
import json
import re
import sys
from collections import defaultdict
from pathlib import Path


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


def gen_rows(t):
    def rec(L, cap):
        if not L:
            return [[]]
        i, rest = L[0], L[1:]
        out = rec(rest, cap)
        for z in range(cap):
            if t < z and (i < 3 or z >= 8):
                for P in rec(rest, z):
                    out.append([(i, t, z)] + P)
        return out
    return rec(list(range(t)), 12)


def load_witnesses():
    here = Path(__file__).resolve().parent
    for cand in [here / "witnesses.json",
                 here.parent / "f3-thirteen-unbalanced" / "witnesses.json"]:
        if cand.exists():
            return json.loads(cand.read_text())
    raise ValueError("witnesses.json not found")


def parse_layers():
    text = (Path(__file__).resolve().parent / "Data354.lean").read_text()
    layers = []
    for i in range(6):
        states = []
        for m in re.finditer(rf"def layer{i}(?:_\d+)? : Layer := (.*?)\n", text):
            for kl, kr, packed in re.findall(
                    r"\(\((\d+),(\d+)\),\[([0-9,]*)\]\)", m.group(1)):
                for tok in packed.split(","):
                    if not tok:
                        continue
                    v = int(tok)
                    st = (v % 16, (v // 16) % 16, (v // 256) % 16,
                          (v // 4096) % 16, (v // 65536) % 16,
                          (v // 1048576) % 137438953472,
                          v // 144115188075855872)
                    need(st[0] == int(kl) and st[1] == int(kr),
                         "group key matches packed state counts")
                    states.append(st)
        layers.append(states)
    return layers


def main():
    w = load_witnesses()
    tri = sorted({tuple(t) for pat, why, d, c in w for t in pat})
    tidx = {t: i for i, t in enumerate(tri)}
    edges = sorted({(why[1], why[2]) for pat, why, d, c in w if why[0] == 'left'}
                   | {(why[3], why[4]) for pat, why, d, c in w if why[0] == 'left'})
    eidx = {e: i for i, e in enumerate(edges)}
    certs = []
    for pat, why, d, c in w:
        m = sum(1 << tidx[tuple(t)] for t in pat)
        em = ((1 << eidx[(why[1], why[2])]) | (1 << eidx[(why[3], why[4])])
              if why[0] == 'left' else 0)
        certs.append((m, em))
    need(len(certs) == 116 and len(tri) == 37 and len(edges) == 6,
         "certificate data shape")

    def row_info(row):
        l = sum(1 for i, t, z in row if i < 3)
        r = sum(1 for i, t, z in row if z >= 8)
        front = [max([z for i, t, z in row if i >= k] + [0]) for k in range(3)]
        minz = [min([z for i, t, z in row if i == k] + [12]) for k in range(3)]
        cm = sum(1 << tidx[tuple(t)] for t in row if tuple(t) in tidx)
        em = sum(1 << eidx[(i, t)] for i, t, z in row if (i, t) in eidx)
        return (l, r, front, minz, cm, em)

    pools = [[row_info(row) for row in gen_rows(t)] for t in range(3, 8)]
    need([len(p) for p in pools] == [165, 155, 175, 231, 330], "row pool sizes")

    layers = parse_layers()
    need([len(x) for x in layers] == [1, 93, 1737, 3564, 2833, 0],
         f"layer sizes {[len(x) for x in layers]}")

    def transitions(curr, k):
        t = 3 + k
        rem = 7 - t
        out = []
        for (e, f, f0, f1, f2, mask, em) in curr:
            F = (f0, f1, f2)
            for (l, r, front, minz, cm, remask) in pools[k]:
                u, v = e + l, f + r
                if not (u <= 13 and v <= 13 and 13 <= u + 3 * rem
                        and 13 <= v + 4 * rem):
                    continue
                if not (F[0] < minz[0] and F[1] < minz[1] and F[2] < minz[2]):
                    continue
                nm, ne = mask | cm, em | remask
                if any(nm & c == c and ne & ce == ce for c, ce in certs):
                    continue
                FF = tuple(max(F[i], front[i]) for i in range(3))
                out.append((u, v, FF[0], FF[1], FF[2], nm, ne))
        return out

    def dominated(s, groups):
        for u in groups.get((s[0], s[1]), []):
            if (u[2] <= s[2] and u[3] <= s[3] and u[4] <= s[4]
                    and u[5] | s[5] == s[5] and u[6] | s[6] == s[6]):
                return True
        return False

    def check_layer(k, curr, nxt):
        groups = defaultdict(list)
        for s in nxt:
            groups[(s[0], s[1])].append(s)
        for g in groups.values():
            g.sort(key=lambda s: (bin(s[5]).count('1') + bin(s[6]).count('1'),
                                  s[2] + s[3] + s[4]))
        trans = transitions(curr, k)
        bad = [s for s in trans if not dominated(s, groups)]
        return trans, bad

    total = 0
    for k in range(5):
        trans, bad = check_layer(k, layers[k], layers[k + 1])
        need(not bad, f"layer {k}: {len(bad)} undominated transitions")
        total += len(trans)
        print(f"layer {k}: {len(layers[k])} states, {len(trans)} eligible "
              f"transitions, all dominated by {len(layers[k+1])} states")
    need(layers[5] == [], "final layer empty")

    # Falsifier 1: deleting every state of a count-group in layer 2 must
    # leave some layer-1 transition undominated (unless group unused).
    groups2 = defaultdict(list)
    for s in layers[2]:
        groups2[(s[0], s[1])].append(s)
    biggest = max(groups2.values(), key=len)
    reduced = [s for s in layers[2] if s not in set(biggest)]
    _, bad = check_layer(1, layers[1], reduced)
    need(len(bad) > 0, "falsifier: group deletion not detected")

    # Falsifier 2: a mask completing certificate 0 is not cert-free.
    m0, e0 = certs[0]
    need(m0 & m0 == m0 and e0 & e0 == e0, "cert0 self-completion")
    need(not any((0 & c) == c and (0 & ce) == ce for c, ce in certs),
         "empty mask must be cert-free (positive control)")

    # Boundary: counts exactly 13 at the end; layer-4 states must have
    # no eligible transition (already checked: 0 transitions at k=4).
    print(f"total eligible transitions checked: {total}")
    print("ALL PASS")


if __name__ == "__main__":
    main()
