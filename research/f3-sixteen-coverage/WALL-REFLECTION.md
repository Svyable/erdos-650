# Boundary reflection: reselect the crossing, not the row

Reflect offsets by x ↦ 3N − x, and negate the absolute marks and the
window start accordingly: k′ = −k − 3N. Multiples and open-window
membership are preserved. For a row of step a, the old crossing
(l,l+a) satisfies l ≤ w < l+a. Its reflected crossing is the reversed
edge unless l=w, in which case advance the reversed edge by a step.
The predecessor w−a is strictly inside the window at either wall if a<N.
Re-extract any ranked packet from the original data after reflection;
do not assume its rows are the literal reverse of the old rows.

Example: N=3, a=2, k=1 gives crossing edges (3,5),(5,7), sharing a
middle mark. Reflection gives (2,4),(6,8), which don't share one.
In a set of m marks with ranks L,H counting marks at most N,2N,
the new counts are m−H+[2N is marked], m−L+[N is marked].

Tested with python3 -O check_wall_reflection.py. Across 573,650 crossing
rows, 21,720 differed from naive edge reversal, 21,090 changed shape
(the number of steps between the interior crossing endpoints), and
22,350 individual edges required re-selection. Across 149,796 mark sets,
the corrected rank counts never failed; the bare swap failed 112,347 times.
These are small integer controls, not counts of infeasible packets.

WallReflection.lean verifies the local crossing, interior predecessor
and change-of-span identities, not the Hall/profile adapter. Lean 4.33.1,
--trust=0, warnings fatal, only standard axioms. Root deduplication and
any savings on the actual coverage tree remain to be checked.
