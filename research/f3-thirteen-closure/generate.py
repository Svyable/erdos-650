#!/usr/bin/env python3
"""Generate kernel-checkable dominated-frontier certificates for (3,5,4).

Reads the reflection witnesses from PR #34, validates every local linear
identity exactly, greedily selects a subset of certificates covering every
exact-count rank leaf, computes dominated-frontier covering layers, and
emits Lean modules whose layer checks are verified by ordinary kernel
reduction (`decide +kernel`).  The generator only emits fixed statements;
it does not decide their truth.
"""
import argparse
import json
import re
import sys
from pathlib import Path


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


# ---------- rank rows (mirror ClosureSearch.genRow) ----------

def gen_row(lo, hi, t, L, cap):
    if not L:
        return [()]
    i, rest = L[0], L[1:]
    out = list(gen_row(lo, hi, t, rest, cap))
    for z in range(cap):
        if t < z and (i < lo or hi <= z):
            for P in gen_row(lo, hi, t, rest, z):
                out.append(((i, t, z),) + P)
    return out


def rows_for(lo, hi, t):
    return gen_row(lo, hi, t, list(range(t)), 12)


def left_count(lo, Q):
    return sum(1 for p in Q if p[0] < lo)


def right_count(hi, Q):
    return sum(1 for p in Q if p[2] >= hi)


def idx_t(p):
    return (p[0] * 12 + p[1]) * 12 + p[2]


def idx_l(p):
    return 1728 + (p[0] * 12 + p[1])


def idx_r(p):
    return 1872 + (p[1] * 12 + p[2])


def mask_of(f, P):
    m = 0
    for p in P:
        m |= 1 << f(p)
    return m


def bad_mask(Q):
    m = 0
    for (i, t, z) in Q:
        for a in range(i + 1):
            for b in range(z + 1):
                m |= 1 << (a * 12 + b)
    return m


def check_mask(Q):
    return mask_of(lambda p: p[0] * 12 + p[2], Q)


def combined_mask(P):
    return mask_of(idx_t, P) | mask_of(idx_l, P) | mask_of(idx_r, P)


def row_data(lo, hi, certs, Q):
    comb = combined_mask(Q)
    union = 0
    for req in certs:
        union |= req
    row_certs = [req for req in certs if req & comb]
    return (left_count(lo, Q), right_count(hi, Q), check_mask(Q),
            bad_mask(Q), comb & union, row_certs)


# ---------- witness validation ----------

def validate_witness(data):
    pat, why, d, coeff = data
    pat = [tuple(p) for p in pat]
    need(d > 0 and len(pat) == len(coeff) and all(coeff), "bad coefficients")
    u = [0] * 12
    for (i, t, j), c in zip(pat, coeff):
        need(0 <= i < t < j < 12 and 3 <= t < 8 and (i < 3 or j >= 8),
             "bad triple")
        u[i] += c
        u[t] -= 2 * c
        u[j] += c
    goal = [0] * 12
    if why[0] == "equal":
        _, i, j = why
        need(0 <= i < j < 12, "invalid order tie")
        goal[i] -= d
        goal[j] += d
    else:
        label, i, j, v, w = why
        need(label in ("left", "right") and (i, j) != (v, w), "bad gap label")
        if label == "left":
            need(i < 3 and v < 3, "bad left label")
        else:
            need(j >= 8 and w >= 8, "bad right label")
        goal[i] -= d
        goal[j] += d
        goal[v] += d
        goal[w] -= d
    need(u == goal, "linear combination mismatch")
    return pat, why


def cert_req(pat, why):
    req = mask_of(idx_t, pat)
    if why[0] == "left":
        _, i, j, v, w = why
        req |= 1 << (1728 + (i * 12 + j))
        req |= 1 << (1728 + (v * 12 + w))
    elif why[0] == "right":
        _, i, j, v, w = why
        req |= 1 << (1872 + (i * 12 + j))
        req |= 1 << (1872 + (v * 12 + w))
    return req


def parse_obstructions(path):
    """Parse reflectObstructionNNN statements; return {index: (pattern, conclusion)}."""
    text = Path(path).read_text()
    out = {}
    for m in re.finditer(
            r"theorem reflectObstruction(\d+) \(x : (?:ℕ → ℤ|Nat → Int)\)\n(.*?)\n    : (.*?) := by",
            text, re.S):
        idx = int(m.group(1))
        hyps = [(int(a), int(t), int(b)) for a, b, t in
                re.findall(r"x (\d+) \+ x (\d+) = 2 \* x (\d+)", m.group(2))]
        out[idx] = (hyps, m.group(3).strip())
    return out


def check_obstructions(witnesses, obstructions):
    need(len(obstructions) == len(witnesses),
         f"obstruction count {len(obstructions)} != witnesses {len(witnesses)}")
    for idx, (pat, why) in enumerate(witnesses):
        need(idx in obstructions, f"missing obstruction {idx}")
        hyps, concl = obstructions[idx]
        need(hyps == pat, f"obstruction {idx} pattern order mismatch")
        if why[0] == "equal":
            _, i, j = why
            need(concl == f"x {j} = x {i}", f"obstruction {idx} conclusion {concl}")
        else:
            _, i, j, v, w = why
            need(concl == f"x {j} - x {i} = x {w} - x {v}",
                 f"obstruction {idx} conclusion {concl}")


# ---------- exact leaves and greedy certificate cover ----------

def exact_leaves(lo, hi, centers):
    pools = []
    for t in centers:
        pool = []
        for Q in rows_for(lo, hi, t):
            pool.append((Q, left_count(lo, Q), right_count(hi, Q),
                         check_mask(Q), bad_mask(Q), combined_mask(Q)))
        pools.append(pool)
    leaves = []

    def rec(k, bad, l, r, comb):
        if k == len(centers):
            if l == 13 and r == 13:
                leaves.append(comb)
            return
        rem = len(centers) - k - 1
        for Q, lq, rq, chk, bd, cb in pools[k]:
            nl, nr = l + lq, r + rq
            if nl > 13 or nr > 13:
                continue
            if nl + lo * rem < 13 or nr + (12 - hi) * rem < 13:
                continue
            if bad & chk:
                continue
            rec(k + 1, bad | bd, nl, nr, comb | cb)

    rec(0, 0, 0, 0, 0)
    return leaves


def greedy_cover(leaves, reqs, allow_partial=False):
    covers = []
    for req in reqs:
        bits = 0
        for n, leaf in enumerate(leaves):
            if req & leaf == req:
                bits |= 1 << n
        covers.append(bits)
    full = (1 << len(leaves)) - 1
    covered = 0
    selected = []
    while covered != full:
        best, best_gain = None, 0
        for idx, bits in enumerate(covers):
            gain = bin(bits & ~covered).count("1")
            if gain > best_gain:
                best, best_gain = idx, gain
        if best is None or best_gain == 0:
            need(allow_partial, "certificates do not cover leaves")
            break
        selected.append(best)
        covered |= covers[best]
    return selected, covers


# ---------- DP simulation (mirror Lean trans/stepC) ----------

def encode_state(l, r, bad, M):
    return l + 16 * (r + 16 * (bad + (1 << 144) * M))


def trans(lo, hi, certs, rem, s, row):
    l = s % 16 + row[0]
    r = (s // 16) % 16 + row[1]
    if l > 13 or 13 > l + lo * rem or r > 13 or 13 > r + (12 - hi) * rem:
        return None

# ---------- dominated-frontier covering layers ----------

def compress_mask(bits, M):
    out = 0
    for i, b in enumerate(bits):
        if (M >> b) & 1:
            out |= 1 << i
    return out


def front_of(Q):
    return tuple(max([p[2] for p in Q if i <= p[0]] + [0]) for i in range(12))


def dominates(u, v):
    return (u[0] == v[0] and u[1] == v[1]
            and all(a <= b for a, b in zip(u[2], v[2]))
            and (u[3] & v[3]) == u[3])


def prune_dominated(states):
    # Sort by a monotone size (frontier sum + mask popcount): a dominator
    # never has larger size, and equal size + domination implies equality,
    # so checking against already-kept states suffices.
    states = list(dict.fromkeys(states))
    states.sort(key=lambda s: (s[0], s[1], sum(s[2]) + bin(s[3]).count("1")))
    keep = []
    for v in states:
        if not any(dominates(u, v) for u in keep):
            keep.append(v)
    return keep


def bad_of_front(front):
    out = 0
    for i in range(12):
        for z in range(min(front[i], 11) + 1):
            out |= 1 << (i * 12 + z)
    return out


def make_cert_info(witnesses, selected, bits, creqs):
    bit_index = {b: i for i, b in enumerate(bits)}
    info = []
    for idx, creq in zip(selected, creqs):
        pat, why = witnesses[idx]
        entries = [(bit_index[idx_t(p)], p[1]) for p in pat]
        if why[0] == "left":
            _, i, j, v, w = why
            entries += [(bit_index[1728 + (i * 12 + j)], j),
                        (bit_index[1728 + (v * 12 + w)], w)]
        elif why[0] == "right":
            _, i, j, v, w = why
            entries += [(bit_index[1872 + (i * 12 + j)], j),
                        (bit_index[1872 + (v * 12 + w)], w)]
        info.append((creq, entries))
    return info


def covering_layers(lo, hi, centers, bits, creqs, cert_info=()):
    """Return (row_layers, state_layers); state_layers[-1] should be []."""
    row_layers = []
    for t in centers:
        rows = []
        for Q in rows_for(lo, hi, t):
            mq = compress_mask(bits, combined_mask(Q))
            rows.append((Q, left_count(lo, Q), right_count(hi, Q), mq,
                         [req for req in creqs if req & mq],
                         check_mask(Q), bad_mask(Q)))
        row_layers.append(rows)
    states = [(0, 0, (0,) * 12, 0, bad_of_front((0,) * 12))]
    state_layers = [states]
    for k, t in enumerate(centers):
        rem = len(centers) - k - 1
        succ = []
        for Q, lc, rc, mq, _, _, _ in row_layers[k]:
            fq = front_of(Q)
            for s in states:
                l, r = s[0] + lc, s[1] + rc
                if l > 13 or 13 > l + lo * rem:
                    continue
                if r > 13 or 13 > r + (12 - hi) * rem:
                    continue
                if any(s[2][q[0]] >= q[2] for q in Q):
                    continue
                m = s[3] | mq
                if any((req & m) == req for req in creqs):
                    continue
                # Project mask to bits of certificates still alive after
                # this center; zero the frontier tail (ranks >= 7 never
                # occur as a future left rank).
                alive_union = 0
                for creq, entries in cert_info:
                    if all(center >= t + 1 or (m >> pos) & 1
                           for pos, center in entries):
                        alive_union |= creq
                m &= alive_union
                front = tuple(max(a, b) for a, b in zip(s[2], fq))
                front = front[:7] + (0,) * 5
                succ.append((l, r, front, m, bad_of_front(front)))
        states = prune_dominated(succ)
        print(f"center {t}: successors={len(succ)} covering={len(states)}",
              flush=True)
        state_layers.append(states)
    return row_layers, state_layers


# ---------- Lean emission ----------

def lean_nat_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def lean_triple(p):
    return f"({p[0]}, {p[1]}, {p[2]})"


def lean_rowd(row):
    Q, lc, rc, mq, row_certs, chk, bad = row
    return (f"([{', '.join(lean_triple(p) for p in Q)}], {lc}, {rc}, {mq}, "
            f"{lean_nat_list(row_certs)}, {chk}, {bad})")


def lean_dstate(s):
    return f"({s[0]}, {s[1]}, {lean_nat_list(s[2])}, {s[3]}, {s[4]})"


HEADER = """import ClosureSearch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxSize 1024
namespace Erdos650ThirteenClosure
"""


def emit(outdir, witnesses, selected, reqs):
    outdir = Path(outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    sel_reqs = [reqs[i] for i in selected]
    union = 0
    for req in sel_reqs:
        union |= req
    bits = [b for b in range(2100) if (union >> b) & 1]
    creqs = [compress_mask(bits, req) for req in sel_reqs]
    centers = [3, 4, 5, 6, 7]
    cert_info = make_cert_info(witnesses, selected, bits, creqs)
    row_layers, state_layers = covering_layers(
        3, 8, centers, bits, creqs, cert_info)

    with open(outdir / "CertData.lean", "w") as f:
        f.write(HEADER)
        f.write(f"/-- Selected certificate bit positions ({len(bits)} bits, "
                f"{len(sel_reqs)} of {len(reqs)} witnesses, greedy leaf "
                f"cover). -/\n")
        f.write(f"def certBits : List Nat := {lean_nat_list(bits)}\n")
        f.write(f"def certReqs : List Nat := {lean_nat_list(creqs)}\n")
        f.write("def cfg354 : Cfg := ⟨3, 8, certReqs, certBits⟩\n")
        f.write("end Erdos650ThirteenClosure\n")

    with open(outdir / "RowData.lean", "w") as f:
        f.write("import CertData\n")
        f.write(HEADER.split("\n", 1)[1])
        for t, rows in zip(centers, row_layers):
            f.write(f"def rowsD354_{t} : List RowD := "
                    f"[{', '.join(lean_rowd(r) for r in rows)}]\n")
            f.write(f"theorem rowsD354_{t}_eq : rowsD354_{t} = "
                    f"(genRow 3 8 {t} (List.range {t}) 12).map "
                    f"(rowDOf cfg354) := by decide +kernel\n")
        f.write("end Erdos650ThirteenClosure\n")

    with open(outdir / "LayerData.lean", "w") as f:
        f.write("import RowData\n")
        f.write(HEADER.split("\n", 1)[1])
        for k, states in enumerate(state_layers):
            groups = {}
            for st in states:
                groups.setdefault((st[0], st[1]), []).append(st)
            group_list = sorted(groups.items())
            f.write(f"def layerGroups354_{k} : "
                    f"List (Nat × Nat × List DState) := ["
                    + ", ".join(
                        f"({l}, {r}, "
                        f"[{', '.join(lean_dstate(st) for st in sts)}])"
                        for (l, r), sts in group_list)
                    + "]\n")
            if k == 0:
                f.write(f"def layer354_0 : List DState := "
                        f"[{', '.join(lean_dstate(s) for s in states)}]\n")
            else:
                f.write(f"def layer354_{k} : List DState := "
                        f"layerGroups354_{k}.flatMap fun g => g.2.2\n")
        for k in range(1, len(state_layers)):
            f.write(f"theorem layer354_{k}_bad : ∀ u ∈ layer354_{k}, "
                    f"u.2.2.2.2 = badOfFront u.2.2.1 ∧ "
                    f"∀ i < 12, u.2.2.1.getD i 0 ≤ 11 := by decide\n")
        steps = ", ".join(
            f"({len(centers) - k - 1}, rowsD354_{t}, layer354_{k + 1}, "
            f"layerGroups354_{k + 1})"
            for k, t in enumerate(centers))
        f.write("def steps354 : List (Nat × List RowD × List DState × "
                "List (Nat × Nat × List DState)) := "
                f"[{steps}]\n")
        f.write("end Erdos650ThirteenClosure\n")

    # Chunked layer checks: bound kernel trials per process.
    chunk_modules = []
    layer_chunks = []
    for k, t in enumerate(centers):
        rem = len(centers) - k - 1
        A, B = state_layers[k], state_layers[k + 1]
        group_sizes = {}
        for st in B:
            group_sizes[(st[0], st[1])] = group_sizes.get((st[0], st[1]), 0) + 1
        max_group = max(group_sizes.values(), default=1)
        trials_per_state = max(1, len(row_layers[k]) * max_group)
        chunk_len = max(1, min(50, 150000 // trials_per_state))
        chunks = [A[i:i + chunk_len] for i in range(0, len(A), chunk_len)] or [[]]
        layer_chunks.append(chunks)
        for ci, chunk in enumerate(chunks):
            mod = f"Chunk354_{k}_{ci}"
            chunk_modules.append(mod)
            with open(outdir / f"{mod}.lean", "w") as f:
                f.write("import LayerData\n")
                f.write(HEADER.split("\n", 1)[1])
                f.write(f"theorem chunk354_{k}_{ci} : checkLayerD cfg354 {rem} "
                        f"rowsD354_{t} "
                        f"[{', '.join(lean_dstate(s) for s in chunk)}] "
                        f"layerGroups354_{k + 1} = true := by decide +kernel\n")
                f.write("end Erdos650ThirteenClosure\n")

    with open(outdir / "SearchDecision.lean", "w") as f:
        for mod in chunk_modules:
            f.write(f"import {mod}\n")
        f.write(HEADER.split("\n", 1)[1])
        for k, t in enumerate(centers):
            rem = len(centers) - k - 1
            chunks = layer_chunks[k]
            if len(chunks) == 1 and chunks[0] == state_layers[k]:
                f.write(f"theorem check354_{k} : checkLayerD cfg354 {rem} "
                        f"rowsD354_{t} layer354_{k} layerGroups354_{k + 1} "
                        f"= true := chunk354_{k}_0\n")
            else:
                concat = " ++ ".join(
                    f"[{', '.join(lean_dstate(s) for s in chunk)}]"
                    for chunk in chunks)
                f.write(f"theorem check354_{k} : checkLayerD cfg354 {rem} "
                        f"rowsD354_{t} layer354_{k} layerGroups354_{k + 1} "
                        f"= true := by\n")
                f.write(f"  show checkLayerD cfg354 {rem} rowsD354_{t} "
                        f"({concat}) layerGroups354_{k + 1} = true\n")
                rw = ", ".join(
                    ["checkLayerD_append"] * (len(chunks) - 1)
                    + [f"chunk354_{k}_{ci}" for ci in range(len(chunks))])
                f.write(f"  rw [{rw}]\n")
                f.write("  rfl\n")
        expr = "layer354_5.isEmpty"
        for k in reversed(range(len(centers))):
            t = centers[k]
            rem = len(centers) - k - 1
            expr = (f"checkLayerD cfg354 {rem} rowsD354_{t} layer354_{k} "
                    f"layerGroups354_{k + 1} && ({expr})")
        f.write("theorem checkSteps354 : checkSteps cfg354 steps354 "
                "layer354_0 = true := by\n")
        f.write(f"  show ({expr}) = true\n")
        rw = ", ".join(f"check354_{k}" for k in range(len(centers)))
        f.write(f"  rw [{rw}]\n")
        f.write("  rfl\n")
        f.write("#print axioms checkSteps354\n")
        f.write("end Erdos650ThirteenClosure\n")

    # Certificate dispatch, extracting pattern triples/edges from the
    # compressed certificate hit.
    bit_index = {b: i for i, b in enumerate(bits)}
    with open(outdir / "CertDispatch.lean", "w") as f:
        f.write("import CertData\nimport RegularReflectionCertificates\n")
        f.write(HEADER.split("\n", 1)[1])
        f.write("""theorem certHit354_impossible {x : Nat → Int}
    (hstrict : ∀ i j, i < j → j < 12 → x i < x j)
    {P : List Triple} (hreal : Realizes 3 8 x P)
    (hbounds : ∀ p ∈ P, p.1 < 12 ∧ p.2.1 < 12 ∧ p.2.2 < 12) :
    certHit cfg354.certs
      (compressMask cfg354.bits (combinedMaskOf P)) = false := by
  show certHit certReqs (compressMask certBits (combinedMaskOf P)) = false
  cases h : certHit certReqs (compressMask certBits (combinedMaskOf P)) with
  | false => rfl
  | true =>
    exfalso
    unfold certHit at h
    obtain ⟨req, hreq, hsub⟩ := List.any_eq_true.mp h
    have hsub' : req &&& compressMask certBits (combinedMaskOf P) = req :=
      of_decide_eq_true hsub
    simp only [certReqs, List.mem_cons, List.not_mem_nil, or_false] at hreq
""")
        if selected:
            f.write("    rcases hreq with " +
                    " | ".join(["rfl"] * len(selected)) + "\n")
        for idx in selected:
            pat, why = witnesses[idx]
            f.write("    · ")
            lines = []
            for n, p in enumerate(pat):
                ni = bit_index[idx_t(p)]
                lines.append(
                    f"have hpat{n} : {lean_triple(p)} ∈ P := "
                    f"mem_of_compressHit {ni} hbounds (by decide) hsub' "
                    f"(by decide) (by decide) (by decide)")
            hyps = " ".join(f"(hreal.1 _ hpat{n})" for n in range(len(pat)))
            lines.append(
                f"have heq := Erdos650RegularRank.reflectObstruction{idx:03d} "
                f"x {hyps}")
            if why[0] == "equal":
                _, i, j = why
                lines.append(
                    f"have hlt := hstrict {i} {j} (by decide) (by decide)")
                lines.append("omega")
            elif why[0] == "left":
                _, i, j, v, w = why
                n1 = bit_index[1728 + (i * 12 + j)]
                n2 = bit_index[1728 + (v * 12 + w)]
                lines.append(
                    f"obtain ⟨p, hp, hp1, hp2⟩ : ∃ q ∈ P, q.1 = {i} ∧ "
                    f"q.2.1 = {j} := "
                    f"exists_leftEdge_of_compressHit {n1} hbounds (by decide) "
                    "(by decide) hsub' (by decide) (by decide) (by decide)")
                lines.append(
                    f"obtain ⟨q, hq, hq1, hq2⟩ : ∃ q ∈ P, q.1 = {v} ∧ "
                    f"q.2.1 = {w} := "
                    f"exists_leftEdge_of_compressHit {n2} hbounds (by decide) "
                    "(by decide) hsub' (by decide) (by decide) (by decide)")
                lines.append(
                    "have hgap := hreal.2.1 p hp q hq (by omega) (by omega) "
                    "(by rw [hp1, hp2, hq1, hq2]; exact heq)")
                lines.append("have h1 := congrArg Prod.fst hgap")
                lines.append("have h2 := congrArg Prod.snd hgap")
                lines.append("change p.1 = q.1 at h1")
                lines.append("change p.2.1 = q.2.1 at h2")
                lines.append("omega")
            else:
                _, i, j, v, w = why
                n1 = bit_index[1872 + (i * 12 + j)]
                n2 = bit_index[1872 + (v * 12 + w)]
                lines.append(
                    f"obtain ⟨p, hp, hp1, hp2⟩ : ∃ q ∈ P, q.2.1 = {i} ∧ "
                    f"q.2.2 = {j} := "
                    f"exists_rightEdge_of_compressHit {n1} hbounds (by decide) "
                    "(by decide) hsub' (by decide) (by decide) (by decide)")
                lines.append(
                    f"obtain ⟨q, hq, hq1, hq2⟩ : ∃ q ∈ P, q.2.1 = {v} ∧ "
                    f"q.2.2 = {w} := "
                    f"exists_rightEdge_of_compressHit {n2} hbounds (by decide) "
                    "(by decide) hsub' (by decide) (by decide) (by decide)")
                lines.append(
                    "have hgap := hreal.2.2 p hp q hq (by omega) (by omega) "
                    "(by rw [hp1, hp2, hq1, hq2]; exact heq)")
                lines.append("have h1 := congrArg Prod.fst hgap")
                lines.append("have h2 := congrArg Prod.snd hgap")
                lines.append("change p.2.1 = q.2.1 at h1")
                lines.append("change p.2.2 = q.2.2 at h2")
                lines.append("omega")
            f.write(("\n      ").join(lines) + "\n")
        f.write("#print axioms certHit354_impossible\n")
        f.write("end Erdos650ThirteenClosure\n")

    (outdir / "chunk-modules.txt").write_text("\n".join(chunk_modules) + "\n")
    return bits, creqs, row_layers, state_layers


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--witnesses", required=True)
    ap.add_argument("--certificates-lean", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--test-mode", action="store_true",
                    help="do not assert final covering layer emptiness")
    args = ap.parse_args(argv)

    raw = json.loads(Path(args.witnesses).read_text())
    witnesses = [validate_witness(d) for d in raw]
    obstructions = parse_obstructions(args.certificates_lean)
    check_obstructions(witnesses, obstructions)
    reqs = [cert_req(pat, why) for pat, why in witnesses]
    leaves = exact_leaves(3, 8, [3, 4, 5, 6, 7])
    print(f"witnesses={len(witnesses)} exact_leaves_354={len(leaves)}")
    selected, covers = greedy_cover(leaves, reqs, allow_partial=args.test_mode)
    if args.test_mode and not selected and witnesses:
        selected = [0]  # exercise dispatch emission on synthetic data
    print(f"selected_certificates={len(selected)} indices={selected}")
    bits, creqs, row_layers, state_layers = emit(
        args.out, witnesses, selected, reqs)
    print(f"certificate_bits={len(bits)}")
    print(f"covering_layer_sizes={[len(s) for s in state_layers]}")
    if not args.test_mode:
        need(state_layers[-1] == [], "covering final layer nonempty")
    print("GENERATE_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
