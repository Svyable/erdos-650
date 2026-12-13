# Mixed-middle anchor sieve for 14–16 labels

Stacked on PR #49 (`research/f3-uniform-collision-glue-dec13`), which
stacks on the pure-three threshold PR #48.  **Lean candidate pending
exact-head CI; no inherited proof status.**  This does not prove
`f3(14)=14`, `f3(15)=15`, or `f3(16)=16`.  No novelty, Palomar, or
upstream claim.

## Where the residual sits

PR #48 (written theorem + finite replay) excludes a Hall-deficient
14–16 label window in which every label has exactly three multiples:
some label has a menu of size at least four.  PR #49 strengthens the
adapter: the collision sieve applies whenever every label has at most
one multiple in the middle band `(k+N, k+2N]`, even if outer bands
contain extra multiples (control: `N=10, k=7, a=8`, offsets
`1,9,17,25` — four multiples, one middle).  So the exact residual is
**mixed-middle**: at least one label has two or more middle multiples
(control: `N=10, k=3, a=7`, offsets `4,11,18,25`).

## Anchor grids: retaining row incidences

Band histogram `(l,m,r)` alone is dead — the sieve below still leaves
14/20/25 profiles at `q=14/15/16`.  What is retained instead is which
middle marks the mixed labels actually hit.  For every regular label
(`0<a≤N`, aligned `a=N∣k` excluded) define

- `firstMiddle` = first multiple after `k+N`, `lastMiddle` = last
  multiple at or below `k+2N`;
- left cell `(first-a, first+a)`, right cell `(last-a, last+a)`.

Both cells have difference `2a` (injective over labels) and sum twice
a middle mark.  A label is mixed iff `first+a` is still in the middle
band, iff `last-a` is still in the middle band (`mixed_iff_first`,
`mixed_iff_last`); then `a<N`, the first middle mark lies in the lower
half of the middle band, the last in the upper half, and the label has
four distinct ordered multiples in the window (`mixed_bounds`).

Split labels into unique-middle `U` and mixed `X`, `s=|X|≥1`.  Three
grids, three sieve packages (`mixed_anchor_sieve`, composing PR #49's
`actual_middle_sieve`, `pair_capacities`, and `collision_sieve`):

1. `U` on inventories `(l,m,r)`;
2. all labels' left cells on `(l,m,r+sp)`, where `sp` is the number of
   **distinct second middle marks** — only mixed labels contribute,
   so `1≤sp≤min(s,m)`;
3. all labels' right cells on `(l+spp,m,r)`, where `spp` is the number
   of distinct penultimate middle marks, `1≤spp≤min(s,m)`.

`MixedFinite.lean` kernel-checks (`decide +kernel`, no axioms) the
finite residual list of `(l,m,r,s)` tuples with `l+m+r=q-1` surviving
all three packages, and `mixed_window_residual` puts every regular
`q`-label / `(q-1)`-mark window with `s≥1` into that list.  Residual
sizes: **138 tuples / 14 profiles** (`q=14`), **234 / 20** (`q=15`),
**311 / 25** (`q=16`).  Minimum mixed count per profile (replay.py,
exact integer arithmetic, both Python modes):

- `q=14`: `(5,3,5):1`, `(4,4,5):2`, `(5,4,4):2`, `(4,5,4):3`,
  `(3,5,5):4`, `(5,5,3):4`, `(3,6,4):5`, `(4,6,3):5`, `(3,7,3):6`,
  `(2,7,4):7`, `(4,7,2):7`, `(2,8,3):8`, `(3,8,2):8`, `(2,9,2):10`.
- `q=15`: `s=1` only `(4,4,6)`, `(5,3,6)`, `(5,4,5)`, `(6,3,5)`,
  `(6,4,4)`; unbalanced profiles force `s≥7`.
- `q=16`: `s=1` only `(4,4,7)`, `(4,5,6)`, `(5,4,6)`, `(5,5,5)`,
  `(6,3,6)`, `(6,4,5)`, `(6,5,4)`, `(7,4,4)`; unbalanced force `s≥7`.

Headline (`fourteen_one_mixed_profile`): **exactly one mixed label at
`q=14` forces the dense `(5,3,5)` profile.**  That profile is closed
for actual windows by the packet argument merged in PR #42 — not
composed here, so the composed statement "a 14-label counterexample
needs `s≥2`, and then only `(4,4,5)`, `(5,3,5)`, `(5,4,4)` survive"
is written, with the `s≤2` profile lists kernel-checked
(`mixedCandidates14_s1/s2`).  Intersecting with the eight regular
14-profiles of PR #42, the anchor sieve raises the mixed-count floor
to `s≥4` on `(3,5,5)`/`(5,5,3)`, `s≥5` on `(3,6,4)`/`(4,6,3)`, and
`s≥6` on `(3,7,3)`.

## Exact remaining gap

The anchor sieve is a necessary-condition filter, not an exclusion:
138/234/311 tuples survive, including `s=1` equality-type profiles at
`q=15,16` where both anchor grids are equality grids for the pure
theorem.  Closing needs row-incidence structure beyond distinct
second/penultimate marks — e.g. the full-menu rank model (PR #51,
external SMT, no kernel certificate yet), equality-grid rigidity for
the `s=1` profiles, or owner-expansion charges for mixed pairs.
Dropping either the unique-subfamily sieve or the anchor sieves
strictly enlarges the residual (replay falsifiers), so both inputs are
load-bearing.  The aligned `a=N∣k` case is excluded throughout and
remains a separate lane.

## PR #49 CI diagnosis (for the stack)

Earlier dedicated-workflow failures on PR #49 were elaboration errors,
not admissions: `WindowGlue.lean:21` omega in `cut_spec` (head
`6de43b9`), then `CollisionBound.lean` type/omega/rewrite errors
(head `fca1a3a`), then a single omega at `CollisionBound.lean:210` in
`collision_sieve` (head `b679bd2`); the `sorryAx` in those logs is
error-recovery fallout.  Head `320ca82` rewrites that step; the main
`Verify Lean proof` check passes at that head and the dedicated
workflow was still queued when this packet was authored.  No proof
status is inherited from either PR.

## Reproduce

    python3 research/f3-mixed-middle-anchor/replay.py
    python3 -O research/f3-mixed-middle-anchor/replay.py

Lean: pinned 4.33.1 / Mathlib `0df444a`, `-DwarningAsError=true`,
exact-head workflow `f3-mixed-middle-anchor.yml` compiles
`PureThreeCore`, `WindowGlue`, `CollisionBound`, `Apex`,
`MixedFinite`, `MixedAnchor` and audits every named declaration for
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
`MixedFinite.lean` is import-free and its finite certificates depend
on no axioms.
