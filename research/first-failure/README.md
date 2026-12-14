# First failure in the open 3N window

Partial proof development. No assertion of any new value of f3. Run
`MATHLIB_NO_CACHE_ON_UPDATE=1 lake update`, then
`lake exe cache get Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Prod`
and `lake env bash verify.sh` from this directory with Lean 4.36.0.

## Hall reduction

For the integer problem move a real left endpoint down to its floor.
Each interior integer of the new window is still interior to the original.
Choose a counterexample with the fewest labels, then shrink N to the
largest step, keeping the origin. Failure persists. Give each label the
finite menu of positive offsets below 3N hitting its multiples.
Hall.hall_core (namespace FirstFailure) obtains a minimal deficient subset
for any failed finite menu system. It must contain every label in this
minimal example. Deleting any one label leaves at least q−1 marks, so the
full union has exactly q−1 marks and every deletion preserves it.
Consequently every mark has at least two owners.

## Aligned capacity

In the original (0,N], (N,2N], (2N,3N) convention let l,m,r count the
marks. At the first cut send step d to (x,x+d), where x is its last hit
at or before N. Subtraction recovers d. In the aligned case N and 2N are
marks. Only (N,2N) can end at 2N. Edges with x<N and x+d<2N have
(l−1)(m−1) slots. Each remaining edge (N,y), y<2N, forces the previous
hit 2N−y in (0,N). These hits are distinct. Therefore

    q ≤ (l−1)(m−1) + min(l−1,m−1) + 1.

Coverage.logged transcribes sorted six-tuples from FirstFailure17.zip.
The overflow test selects 36 rows (1,2,5,4,7,8,9 by size 10 through 16).
Certificates.refute targets the weaker CutModel on those rows.
Window.aligned_steps targets the concrete integer cut bound. This is a
direct counting argument, independent of solver statuses.

## Boundary

The formal Hall lemma is generic. The translation through minimal label
count, shrinking, strip cardinalities, and assembly of all model clauses
still requires Lean proofs. The other 123 profiles require further
exclusions. No real-phase theorem, complete SMT proof trace, or priority
claim is supplied. Check the replay before assigning kernel status.
