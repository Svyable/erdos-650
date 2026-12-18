# Seam battery and cut ranking for the 16-label coverage tree

Branch of `research/f3-rank-template-dec18` (head d2aa2a7). Two batteries:
an exact oracle that tests the tree's rules on real integer windows, and a
ranking of new cuts by **nodes removed from the 16-label tree** (n = 15 marks,
48 root profiles), with the 15-label tree (n = 14) used only as a proxy.

Every number below is a measured count unless it says *sampled*.

## Battery 1: seams (rules tested on real windows)

`gen.py` builds actual windows `(k, k+3N)` with labels `D ≤ N`, weighted toward
marks on the walls `N` and `2N`. `oracle.cpp` rebuilds each label's rank block
and runs the tree's own code (`cut_tree.cpp`) on it.

| Run | Objects | Rule failures |
|---|---|---|
| Real windows, n ≤ 15 | 200,000 (588,756 blocks, 180,479 wall rows, 660,879 pairs, 158,007 shared-middle pairs, 331,125 wall pairs, 658,033 families) | 0 |
| Controls: Lemm 17/16 and tight 15/15 | 2 | 0 (ownership ≥ 2 on every middle rank) |
| Mutated blocks (c = 1 middle rank shifted) | 93,802 | every rule fires (e.g. Closure 111,873; compatible 50,872) |

Rules covered: block shape and AP, step bound, Long ends and seven points,
strict anchor, pair compatible / fits / extended outer pair, family Closure,
ExactSpan signs and equal-step cut, divisibility cut.

`smt/smtcheck.py` evaluates every assert of the sweep's SMT text
(`../f3-first-failure/full_menu.py` + `strengthen.py`) exactly on a real window
with each Boolean set to its true meaning. 10,000 random windows
(~8.5M structural asserts: edges, extension tests, coupled transport, flags,
anchor): 0 failures. Lemm 17/16 passes the full config (counts, ownership,
sliding, anchor). 300/300 mutated windows caught. Not testable on generic real
windows: the deficiency-dependent parts (counts, ownership, sliding spans,
anchor first failure), since a random window is not deficient.

**No seam found in any tested rule.**

## Battery 2: cuts, ranked by nodes removed from the 16-label tree

`--outer --signs --leafspan --survive`, all 48 profiles (`results/`):

| Cut | Nodes | Removed | Leftover families |
|---|---|---|---|
| base | 24,203,950 | – | 17 |
| divisibility (`--crt`) | 20,382,855 | 3,821,095 (15.8%) | 2 |
| ownership (`--own`) | 23,729,715 | 474,235 (2.0%) | 17 |
| both | 19,977,573 | 4,226,377 (17.5%) | 2 |

15-label proxy: base 1,001,420; `--crt` 885,228 (11.6%); `--own` 988,229;
both 873,496. Ratio closure (`--crt2`) and a depth-2 span check removed
almost nothing (1,000,403 and 1,001,420). Leaf ExactSpan killed nothing.

Largest profile gains from the divisibility cut: (4,11,1) 4,755,967 → 4,031,622;
(5,11,0) 3,511,534 → 2,873,615; (4,10,0) 2,835,718 → 2,270,493.

### Divisibility cut (sound)

When ExactSpan's reduced step vectors satisfy `va = p·vb` (p = 2..6), the
labels satisfy `a = p·b` exactly, so every point of `a` is a point of `b`.
Then `a`'s last point ≤ N is at or before `b`'s, each middle point of `a` is a
middle point of `b`, consecutive ones are `p` apart in `b`'s list, and `a`'s
first point > 2N is at or after `b`'s. A family breaking this is cut.
`DivisibilityCut.lean` proves this index statement in integer arithmetic
(standard axioms). It is not yet tied to `PacketRules.Model`, whose blocks do
not carry `c ∣ k + x r`; that bridge is the open step before the tree can use it.

### Ownership cut (sound only with a refactor)

In an inclusion-minimal deficient family every middle rank has at least two
owners (H−1 at least one in the strict case). Needs the minimal-deficit
refactor of the model before it can be used.

### Leftover families

All 17 base survivors (and so the 2 divisibility survivors) are infeasible
once the frame and step inequalities are added (`frame_lp.py`, exact
Fourier–Motzkin with N = 1). This is the same idea as the full-frame Farkas
certificates for the 30 leftovers built in the three-row shortcut work, so it is
not counted as new here.

## Replay

`bash check.sh` (about 45 s): oracle on 50,000 windows and the controls,
15-label totals with and without the cut, and the (5,9,0) survivors 3 → 0.
The workflow also builds `DivisibilityCut.lean` and audits its axioms.
