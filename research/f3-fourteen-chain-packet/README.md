# Fourteen-label chain packet: four regular profiles excluded computationally

Exact scope: this is a computational certificate plus a Lean finite core.
It excludes the regular fourteen-label / thirteen-mark open-`3N` profiles
`(3,5,5)`, `(5,5,3)`, `(4,4,5)` and `(5,4,4)` at the packet level described
below.  It does **not** prove `f₃(14)`: profiles `(3,6,4)`, `(4,6,3)`,
`(3,7,3)`, `(4,5,4)` and the aligned `(3,5,3)` case remain open in this
lane.  It does not address the original open-`2N` Erdős problem.  No novelty
or priority claim.

## Packet and the missing chain condition

PR #42 gives the profile-independent translation from an actual regular
window to packet rows: for each middle mark, an antichain of rank triples
`(i,t,j)`, left count = first-cut indegree, right count = second-cut
outdegree, rows pairwise compatible, AP equation in rank values, and left
gaps distinct.  The eight remaining regular profiles were
`(3,5,5)`, `(3,6,4)`, `(3,7,3)`, `(4,4,5)`, `(4,5,4)`, `(4,6,3)`,
`(5,4,4)`, `(5,5,3)`.

The new condition is menu matching.  A label menu with exactly one middle
term gives a triple with `i` in the left strip and `j` in the right strip.
A menu with at least two middle terms gives a left-only triple
`(i,t0,t1)` and a right-only triple `(t_{s-2},t_{s-1},j)`, where
`t0<...<t_{s-1}` are its middle terms.  Left-only and right-only triples
therefore match bijectively, with equal gaps.  This is the packet form of
the PR #48 pure-three consequence that a first failure at 14 labels cannot
be all unique-middle menus.

Menus with at least three middle terms need care: their step is `< N/2`,
so they have at least two left-band and two right-band terms.  Translated
first-cut pairs `((w,t),(w+a,t+a))` and `((w,t+a),(w+a,t+2a))` are
disjoint, and both cells of a pair cannot be first-cut edges because their
gaps would be equal.  Hence such a menu forces at least two missing cells
on each cut.  In particular it is impossible in `(3,5,5)` and `(5,5,3)`,
where one cut has only one missing cell (`3*5-14=1`).  The replay applies
this translated missing-cell test, together with extra-term and spacing
relaxations, to every generalised matching.

## Computational certificate

`genchain.c` enumerates packet-row leaves satisfying antichain rows, exact
counts `14/14`, pairwise compatibility, and the generalised matching
condition.  Counts:

| profile | generalised leaves | with translated matching | exact certificates |
|---|---:|---:|---:|
| `(3,5,5)` | 275 | 275 | 275 Farkas |
| `(5,5,3)` | 275 | 275 | 275 Farkas |
| `(4,4,5)` | 14227 | 728 | 727 Farkas + 1 forced equal gap |
| `(5,4,4)` | 14227 | 728 | 727 Farkas + 1 forced equal gap |

For each surviving leaf, `certificates.json` stores an exact rational
Farkas certificate for the system consisting of packet AP equations,
matched gap equalities, strict mark ordering, band inequalities
`x_{l-1} ≤ N < x_l`, `x_{l+m-1} ≤ 2N < x_{l+m}`, `0<x0`, `x12<3N`, and
gap-at-most-`N` inequalities.  The one structured survivor in each of
`(4,4,5)`/`(5,4,4)` is LP-feasible but has a forced equal pair of left
gaps, contradicting gap distinctness; its certificate is exact as well.

`replay.py` is stdlib-only exact rational verification.  It reruns the
enumerator, recomputes matchings and the translated test, verifies every
certificate, and includes positive, tamper-falsifier and boundary controls.

## Lean finite core

`ChainPacketCore.lean` kernel-checks the arithmetic of the 562 deduplicated
Farkas patterns (`all_farkas_patterns_valid`, `decide +kernel`), and proves
abstract Farkas soundness and the two-missing-cells translated-pair lemma.
Axiom audit is standard-only.  The Lean file does not by itself formalise
enumeration completeness or the actual-window adapter; that composition is
the remaining formalisation wall, together with the four regular profiles
and aligned case above.

## Remaining wall

- `(3,7,3)`: 66 two-middle chain leaves, all LP-infeasible in exploration,
  but generalised enumeration with at least-three-middle menus did not
  finish in this lane.
- `(3,6,4)`/`(4,6,3)`: 1539 two-middle chain leaves each, all LP-infeasible
  in exploration; generalised enumeration unfinished.
- `(4,5,4)`: 11510 two-middle chain leaves, two structured LP survivors
  with forced equal gaps in exploration; generalised enumeration unfinished.
- Aligned `(3,5,3)`: as `(4,6,3)` with anchors `x3=N`, `x9=2N` and the
  exceptional `N` menu removed, 8731 two-middle chain leaves, all
  band/anchor LP-infeasible in exploration; generalised menus with at
  least three middle terms unfinished.

Next flip: a faster generalised enumerator (pattern pruning plus
translated-missing budget during row search) or a uniform collision-charge
argument for broken menus, then Lean composition of enumeration
completeness with the packet adapter.

## Reproduce

```sh
F3_MATHLIB=/path/to/pinned/mathlib bash research/f3-fourteen-chain-packet/check.sh
```
