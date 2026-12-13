# Full-menu rank attack: the 14–17 threshold

**Status: computational relaxation / written transport / Lean adapter candidate.**
No claim of f3(14)=14, f3(15)=15 or f3(16)=16 yet. All solver results here
are external QF_LRA answers, not Lean kernel receipts. No finite N cutoff.

## Exact relaxation

Let S be an inclusion-minimal deficient subset of q labels. Its exact
neighborhood G has q-1 marks (each deletion has a matching), and every
mark has at least two distinct owners. Normalize sorted offsets by N
so 0<z_0<...<z_(q-2)<3, with half-open cut bands (0,1], (1,2], (2,3).

For each a in S choose the consecutive a-multiples straddling the first
cut, u<=1<v, so v-u=a/N in (0,1]. These marks are inside the window,
including for a=N in the aligned case. Distinct labels yield distinct
gaps and distinct first-cut edges. Select exactly q such edges.

If an edge joins ranks i,j, write d=z_j-z_i. For each negative h,
z_i+h*d must either be <=0 or occur at a rank <=i+h, because all
intermediate progression marks occur. For each h>=2, z_i+h*d must
either be >=3 or occur at a rank >=j+h-1. It suffices to check
-i-1 <= h <= g-j+1, since the terminal step on each side is forced
out of the window by the rank count; no other interior step is possible.
Ownership is exactly membership in this progression. Require >=2
selected owners for each mark. The actual integer window supplies every
constraint; the model forgets cross-label congruence compatibility.
UNSAT of this relaxation suffices *mathematically* for exclusion,
once the encoding and certificate are verified; SAT need not lift to
a genuine integer window.

For an aligned exceptional N label, insert the anchors at 1 and 2,
and select their common edge. No use of a false gap identity for
asymmetric strict-cut slots. For regular windows, exclude the single
exceptional edge of gap 1 from offset 1. The existing regular ordered
capacity and aligned strict-slot Ferrers bounds filter profiles at each
q. Reflection of an aligned window is legitimate because the actual
strict strips exclude both fixed anchors. We test both orders for
regular half-open profiles, not assuming reversal preserves them.

## Solver receipts (2026-12-13)

The QF_LRA engine in libz3.so.4 returned the following results in the
authoring runtime. Short timeouts for the larger profiles deliberately
produce UNKNOWN rather than a false exclusion.

q=14: all nine regular profiles from #39, plus strict aligned (3,5,3)
with the two anchors reinserted (full profile (4,6,3)), UNSAT.
The regular profiles were (3,5,5),(3,6,4),(3,7,3),(4,4,5),(4,5,4),
(4,6,3),(5,3,5),(5,4,4),(5,5,3). Both orientations tested. The first
(4,6,3) run timed out; the 30-second retry returned UNSAT.
All ten models returned UNSAT within 30 seconds per instance.
The fixed Lemm 17-label witness (N=1811, 16 marks) returns SAT under
the same model. A proof-producing replay of regular (3,5,5) returned
UNSAT and a Z3 proof object (~314 KB); no independent proof checker yet.

q=15: base model UNSAT 13 of 23 filtered profiles; 10 UNKNOWN.
UNSAT regular: (3,5,6),(5,3,6),(4,4,6),(2,9,3),(3,6,5),(6,3,5),
(4,5,5),(3,7,4),(3,8,3). UNSAT aligned full profiles:
(5,5,4),(3,8,3),(4,6,4),(4,7,3).
Two alternate encodings additionally returned UNSAT on regular
(5,4,5) and (6,5,3); those results are experimental (not in scan.py).

q=16: base model UNSAT 12 of 33 filtered profiles; 21 UNKNOWN.
UNSAT regular: (2,9,4),(4,4,7),(6,3,6),(3,6,6),(2,10,3),
(3,7,5),(3,8,4). UNSAT aligned full profiles:
(6,4,5),(4,6,5),(3,9,3),(5,5,5),(4,7,4).

No SAT deficient instance at sizes 14–16 was found. This does NOT establish
their impossibility: UNKNOWN is not UNSAT; even external UNSAT is not
yet the demanded kernel certificate.

## Lean bridge

FullMenuRank.lean stacks on the actual rank adapter #42, rather than
copying a separate rank convention. It formalizes candidate lemmas:
- progression_rank_distance: each consecutive step costs one rank;
- same_label_rank: same-label displacement has a nonnegative integral
  step count bounded by rank distance;
- full_first_cut and first_rank_edges_card: no aligned exception;
- rank bounds for the cut edges;
- owner_rank_menu: all actual owners appear in the stepped rank menus;
- double_owner_of_minimal: every mark has at least two owners.

These are new candidate declarations, not the complete translation of
the solver formula. The Lean proof must be checked on the exact head.
The next missing bridge is an independently verified proof checker
(e.g. Boolean resolution plus checked exact linear inequalities), or
equivalent finite rank certificates. Do not import Z3 UNSAT as an axiom.

## Replay

    python3 research/f3-full-menu-rank/scan.py --control
    python3 research/f3-full-menu-rank/scan.py 14 3 5 5 0 30000 --proof
    python3 research/f3-full-menu-rank/scan.py 14 4 6 3 1 30000

Here aligned profiles are **full** half-open profiles, not the strict
profile printed in #41. The new Lean module requires pinned Mathlib
0df444a and Lean 4.33.1 plus the #42 modules.
No Palomar, FC, or novelty claim.
