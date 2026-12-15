# Thirteen-label defect concentration

Status: unconditional finite profile exclusion, not f3(13)=13.
Parent: PR #29 at 238aebf3b62dcb67d0d4ecaaddbc89d00a9b4a8a.
Uses unchanged Extremal and Regular geometry and actual Window definitions.
The parent #29 twelve-label conclusion is not a new result here.

## New mechanism
If two rows have degrees d1,d2 in an L-by-M grid, total occupancy
is at most (|L|-2)|M|+d1+d2. Equality in the one-row version forces
every other row full. The dual statement holds for columns.

In the (3,5,3) profile, the first right row can have at most one edge:
two reflected predecessor rows in the left grid have at most three
edges each, forcing at most eleven left edges. The right graph has
13 edges, so every other right row is full. Every right column has
degree at least four. A last-middle left edge exists and reflects
to a right column of degree at most three. Contradiction.
This independently excludes an eleven-neighbor shape already ruled
out by the stronger twelve-label theorem; it is not the main gain.

The stronger new attack is (2,7,3), a twelve-neighbor profile.
The last middle column has exactly one left edge: two would force
two right columns of degree at most two and thus at most eleven
right edges. All other left columns are full. Let t<u be the last
two middle points and let a<b be the two left points. Reflection
at u supplies a right point z whose right column has degree <=2.
For any left edge at t, the reflected right column has degree <=3:
all earlier right-edge predecessors fit in L and only one middle
point is later. A distinct reflected right column would force at
most 2+3+7=12 right edges. Thus the two successors at t must be
u,z, in that order for b,a. The successor from u must use b,
since its left point exceeds a. The equations give
    u=t+g, b=t-g, a=t-3g, z=t+3g, g>0.
The actual edge (b,t) has label g, and the missing earlier multiple
2b-t=t-2g lies strictly between a and b. Actual multiple closure
forces this point into the left strip, contradicting its size two.

LeftGapClosed and RightGapClosed capture only this interior
predecessor/successor closure. Both follow from the actual Window.
Reflection of the finite inventories and edges (negation and swap)
transports Geometry and RightGapClosed to LeftGapClosed, without
changing half-open cut endpoint conventions. This excludes (3,7,2).

## Exact surviving gate
For 13 labels in a regular actual Window, if |G|<=12 then
actual_thirteen_profiles proves precisely the following necessary
list: (3,5,4), (4,5,3), (3,6,3), (4,4,4).
All have twelve neighbors. The aligned N-in-S, N|k case is outside
the theorem. Eliminating these four profiles and the aligned case,
then transporting via the existing Hall interface, is still owed.
No full f3(13) claim, no historical priority claim.

## Verification
Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
The parent modules and new module compiled locally with fatal warnings.
19 named audits of the new module: only propext, Classical.choice,
Quot.sound. Two kernel controls: a missing interior predecessor
violates closure, and the one-row capacity is attained.
Normal and optimized Python each checked 23,333 actual regular
windows, 303,329 prefix-column inequalities, 2,000 grid controls.
No deficient window observed; finite sampling is not a proof.
The closure falsifier tests the definition, not independence from
every other Geometry hypothesis.

Reproduce with F3_MATHLIB=/path/to/pinned/mathlib bash
research/f3-thirteen-defect/replay.sh (cache already prepared).
Dedicated GitHub CI is separate; no inherited or full-repo CI claim.
