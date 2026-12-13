# Ordered reflection capacity for open-3N fourteen-label windows

A refinement of the suffix argument from the thirteen-label branch, not a resolution of f₃(14) or the original open-2N Erdős problem.

For every geometry E ⊆ L × M and F ⊆ M × R admitting the exact reflection operations in the parent definition, put d = |L||M| − |E|. For a right edge (t,z), the inclusive suffix at t in M has length at most the inclusive suffix at z in R plus d. This follows by reflecting the available first-cut row above t into right-strip marks at or above z. Descending ranks therefore inject F into the ordered rectangle of (i,j) with 1 ≤ i ≤ |M|, 1 ≤ j ≤ |R|, i ≤ j+d. The symmetric bound is obtained by reflection. The exact bound is the sum of min(|M|,j+d) over j, not the old rectangular overestimate.

For genuine regular windows with fourteen labels and exactly thirteen marks, this rules out four more cardinal profiles: (2,7,4), (2,8,3), and their reversals. Nine remain at the numeric layer. In the aligned case with at most thirteen marks, after removing the two known boundary points, the only strict-strip profiles are (2,7,2) and (3,5,3).

The (5,3,5) rank model has only four compatible exact-count leaves. Each contains the same four APs forcing two different first-cut edges to have equal gaps. The finite packet theorem proves the contradiction for its exact hypotheses; the actual geometric rank-packet adapter for this profile is **not** included.

Replay: F3_MATHLIB=/path/to/pinned/mathlib bash research/f3-fourteen-ferrers/check.sh. The script checks Lean 4.33.1, fatal warnings, standard transitive axioms and an independent integer replay under Python normal and optimized modes.
