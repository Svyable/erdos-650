# Window-local Hall cuts for the open-`3N` first-failure search

Status: written semantic reduction and exact finite controls. No new
`f3` value, Lean proof, solver exclusion, or novelty claim.

The goal is `f3 16 = 16`, to compose with dilation and the 17-label
obstruction. The [210-case sweep](../f3-sixteen-sweep/) is an external
solver receipt. This branch targets one semantic strengthening plus an
exact certificate interface, not the remaining solver-proof replay.

## Exact reduction

Take an ambient open window `(a,b)`, a finite label family `A` of size
`q`, and the finite set `M` of **all** marks owned by at least one label
inside it. Here a mark is owned by label `d` exactly when it is a multiple
of `d`. Set `B = {a,b} ∪ M`.

There exists a strict subfamily `S ⊊ A` and a subwindow of length
`3 max S` inside the ambient window in which `S` cannot be matched
if and only if a test below fails. Empty families always pass.

For every `u<v` in `B`, take eligible labels
`E = {d ∈ A : 3d ≤ v−u}`. Keep only the owned marks strictly between
`u` and `v`, and test their bipartite matching:
- If `E ≠ A`, test `E`.
- If `E = A`, test each family `A \ {d}`.

Forward: extend the deficient subwindow to the last endpoint in `B`
at or before its left endpoint and the first endpoint in `B` at or
after its right endpoint. No mark enters the strict interior, and
length only increases. A strictly smaller bad family is contained in
one tested family, which cannot match either.

Backward: if a tested nonempty family cannot match, shrink from the
same left endpoint to length `3 max S`. This fits by eligibility.
Removing marks cannot restore a matching. In a real first failure at
`q`, the smaller family is impossible. This uses the same strict-open
definition as the existing threshold targets.

## How to use this

At an integer-certificate or exact SMT candidate, a matching failure
returns a set of labels and a Hall deficiency in their **owned** marks.
Unused marks in the window do not repair that deficiency. For a Lean
adapter, prove the endpoint extension and shrink steps on the canonical
window, then reuse the existing matching/Hall interface. For the solver,
emit cuts only after verifying that ownership is exact, not merely a
subset of the actual multiplications. An underapproximation of ownership
can create a false deficiency. Unselected continuation disjunctions
must not be dropped.

## Replay

`node research/f3-window-local-hall/check.js`

The oracle enumerates label subsets and exact neighborhoods independently
of augmenting-path matching. The fixed-seed controls cover 31,444 integer
intervals across 347 synthetic systems, including 1,974 intervals where
an owned-neighborhood deficiency survives counting all interior marks.
These are logic controls, not arithmetic counterexamples. The exact CRT
17-label gadget is a separate control: rank 16 in the whole window and
no rejection in the 153 endpoint-pair tests for proper subfamilies.
