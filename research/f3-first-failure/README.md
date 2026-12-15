# First-failure hunt from both sides — 2026-12-13

Scope: the strict open-3N free variant of Erdős #650, not the solved
original 2N theorem. Base main 48efbc918c7e0d3c05b40313e94bc534ddc65c7c
contains the exact upper frontier from PR45. Lower through 13 is verified
on draft PR37. No priority or external submission claim.

## New written reductions and Lean candidates

For a nonempty label family, shrink N to max A: GoodAtMax m r iff Good m r.
When seeking a *first* failing cardinality q, all smaller Good j j are
available by minimality. If a proper j-label family B has largest label a_j,
any contained subwindow of length 3a_j must contain at least j actual
marks. With ordered marks g_1,...,g_(q-1) and endpoints g_0=x,
g_q=x+3N, every span g_(i+j)-g_i is strictly less than 3a_j.
For j=q-1 this forces endpoint clearance after deleting the largest label.
This condition is stronger than merely requiring full matching for the
same original window. It is a necessary condition only for first failure,
not for arbitrary minimal-inclusion counterexamples.

Minimal Hall dual: every nonempty T subset of the actual neighborhood has
at least |T|+1 owners. Remove all those owners, apply the proper-subfamily
Hall inequality, and count the remaining marks outside T.

For half-open bands, reflection with e1,e2 indicating occupancy exactly at
N,2N sends (l,m,r) to (r+e2,m-e2+e1,l-e1), swapping e1,e2. Actual
reflection is achieved about a sufficiently large common multiple of the
labels, preserving divisibility and a positive starting point. For a
self-reflected regular case the maximal-label phase may be taken <=1/2.

FirstFailureSliding.lean and BoundaryReflection.lean implement these
candidate lemmas. TightFifteen.lean is a new exact arithmetic 15/15
positive control; all three modules require their own exact-head CI.
Do not inherit any parent's proof status. Solver certificates are not
imported as hypotheses or axioms.

## External SMT receipts (not kernel certificates)

All cases use normalized rational coordinates, no numerical N cap.
The profile filter and original results are from PR51. Added constraints
are selected gap=1, redundant second-cut gap transport, dual owner cuts,
sliding spans and boundary flags, as appropriate. "UNSAT" means the external
QF_LRA solver returned UNSAT, not that Lean has proved the model empty.

14: all nine regular plus one aligned profile already returned UNSAT in PR51.

15: baseline 13/23 UNSAT. Additional whole-profile UNSAT in this attack:
- (3,9,2) regular and (4,8,2) aligned: coupled + pair dual, 4s timeout.
- (6,4,4) and (6,5,3) regular: max anchor + coupled, 7s.
- (5,4,5) regular and (5,6,3) aligned: anchor + coupled + top 3 spans, 5.5s.
- (4,6,4) regular: anchor + top 3 spans, 16s.
Remaining whole profiles (5,6,3), (5,5,4), (4,7,3) are regular. Apply
the boundary-corrected reversal: (5,6,3) reflects into excluded profiles
for every flag pair. The other two reflect into excluded profiles unless
both cuts are occupied. Their both-cut cases independently returned
UNSAT in base and coupled models with anchor and top spans (14s timeout).
Hence 23/23 first-failure profiles covered computationally, including
reflection, NOT a completed Lean exclusion.

16: baseline 12/33 UNSAT. Additional whole-profile UNSAT at (7,4,4)
and (3,10,2), regular, anchor+coupled, 6s. Remove reflected cases and
nonlisted filtered profiles; 24 symmetry-class representatives remain.
18 returned UNSAT with fixed flags, anchor, top 3 spans (5 or 5.5s);
the last two successes used coupled (8s). List:
    regular (4,5,6) flags 10,00
    regular (5,4,6) flags 10,00 [00 coupled]
    regular (4,6,5) flags 11,10,01
    regular (6,4,5) flags 11,10
    regular (5,5,5) flags 11,10
    regular (3,9,3) flags 11,01,00 [00 coupled]
    regular (4,7,4) flags 11,10
    regular (5,6,4) flags 11
    regular (4,8,3) flags 11
Six unresolved representatives (all returned unknown with 8s coupled):
    regular (4,6,5) flags 00
    regular (5,5,5) flags 00
    regular (4,7,4) flags 00,01
    aligned (4,8,3) flags 11
    aligned (5,6,4) flags 11
The aligned full profiles include the anchors. Strict versions are
(3,7,3) and (4,5,4). No SAT witness at 14–16 in these sweeps.
A timeout is not a mathematical exclusion. A proof-producing solver
and independently verified translation/checker are still needed.

## Upper side: actual arithmetic and exact controls

For every 14–17-label subfamily of the compact PR47 Lemm witness, use
N'=max(subfamily). Sweep all integer starts at which the union changes
within ±100*1811 of the witness origin. 5,359,657 events; minimum marks
for sizes 14,15,16,17 respectively 15,15,16,16. This is exhaustive only
within the declared interval of starts and the fixed 17-label donor.

An independent 12-second randomized full-menu mutation search evaluated
12,027,707 proposed moves on 15-mark sets, 848 restarts. Best was 15
distinct gaps, not 16. Proposals can revisit configurations. The raw
15-gap relaxed configuration at N=122 failed generalized CRT compatibility.
A shear/scale of its pure-three rows produced a genuine new 15/15 control
at N=421 and X=110796530642924944117119659579566385, with full matching rank
15. It is an upper-side *tight control*, not a smaller failing family.
The exact menus and matching are checked by replay.py. Prior 17/16
witness satisfies every added sliding-prefix inequality, so the necessary
conditions do not accidentally exclude the positive counterexample.

## Reproduction

    python3 research/f3-first-failure/replay.py --sweep
    python3 -O research/f3-first-failure/replay.py
    python3 research/f3-first-failure/strengthen.py --control
    python3 research/f3-first-failure/strengthen.py 15 5 5 4 0 --flags 1 1 --top --timeout 14000
    python3 research/f3-first-failure/strengthen.py 16 5 4 6 0 --flags 0 0 --top --coupled --timeout 8000
    python3 research/f3-first-failure/strengthen.py 16 5 5 5 0 --flags 0 0 --top --coupled --timeout 30000

The external solver results were observed locally with libz3.so.4.
Exact-head Lean verification pending at commit. Full f3(14), f3(15),
f3(16) and the exact first failure remain unresolved.
