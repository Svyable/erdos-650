# Saturation signatures, missing-center stars, and minimal sumset paths

Parent: PR #17, a3caf0bb76ec4dba8813a83286700ab7b1ec87bf.
The existing 3N definition and actual-neighborhood model are unchanged.
This is a finite AP-capacity bridge towards f3(12), not a solution of
f3(12), the general 3N problem, or Erdős460.

Three independent mechanisms:

1. A full rectangle with injective differences has injective sums.
   When its area equals the size of the permitted sum set C, it exhausts
   C, giving exact min/max signatures. Three heavy rows on four columns
   with four sums have pair intersections of size two and triple
   intersection of size one. The common minimum of the first two
   rectangles and the common maximum of the last two lie in that
   singleton triple intersection, although they must be distinct.
2. In a 4x4 grid with three permitted sums, nine cells would give one
   row of degree three and three of degree two. Each light row must
   contain the heavy row's missing column d and a heavy-row column.
   The heavy row and the three light entries in column d separately
   exhaust C. Normalize the three heavy columns by subtracting d.
   Their differences are nonzero and no two are opposites, by injectivity
   of the original differences. Every normalized value has a sum
   successor in the normalized set, since each light row also has an
   interior entry. This is impossible for three ordered nonzero integers
   with no opposite pair (finite case proof in Lean).
3. For two ordered three-point sets, five increasing sums along a
   monotone path exhaust the output set if it has size at most five.
   Every other cell is trapped between those ranks; this forces equal
   constant steps. In a full 3x3 AP grid with at most five last
   coordinates, apply this to negated left endpoints and doubled
   midpoints. The equal steps force two selected APs to have equal gap.

The all-profile wrapper uses injectivity of each pair projection.
Nine APs on at most eleven total coordinates force either two sizes
equal to three (the third at most five) or a permutation of (3,4,4).
The endpoint-endpoint 3x3 rectangle is excluded by rectangle capacity;
the other two 3x3 projections by the path theorem (reverse AP if needed).
The remaining profiles are excluded by the two saturated-grid arguments.

The eight-AP control uses left {0,2,4}, middle {51,52,55,56},
right {100,102,108,110}; its eight distinct-gap APs are in SharpAP.lean.
Thus the abstract capacity eight is sharp; this is not a witness to a
twelve-label divisor obstruction. For an actual neighborhood of size
eleven, the existing certified good_model adapter transfers any AP
capacity theorem with the same hypotheses. The aligned endpoint has
two deleted anchors and the older nine-coordinate cap six. The scalar
identity P+2t+4r+h=60 with r,h<=1 would now be contradicted in BOTH
endpoint cases by P<=42. That pair estimate remains unproved here.
No canonical f3(12) claim.

Tests independently check three-point successor closure (including zero
and opposite-pair deletion controls), minimal paths and the six-sum
boundary, restricted grids, and the explicit ordered eight-AP witness.
The universal statements use mathematical proofs, not the test outputs.

Toolchain: Lean 4.35.0-rc2, Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55.
Run F3_ELEVEN_MATHLIB=/absolute/path/to/pinned/mathlib bash
research/f3-saturation-signatures/replay.sh with dependency cache prepared.
No priority or external adoption claimed.
