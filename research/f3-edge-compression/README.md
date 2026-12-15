# A bounded gap test for the open 3N window

**Certified reduction target.** The missing proposition is `ThreeEdge.GapBound 16`.
The threshold at seventeen remains conditional. The code does not import solver
logs or infer coverage from an enumeration of profiles.

For every n from 0 through 15 and every integer N from 1 through 5^(n+1),
take n distinct integer marks strictly between 0 and 3N. Form all directed
edges of positive length at most N. Delete an edge (i,j) if its arithmetic
progression needs an absent predecessor or successor edge inside the open
window. Repeat until stable. Count distinct lengths of surviving edges.
The sole remaining bound asks if that count is always at most n.

## Why a bounded test suffices

* `deficit` in `HallGraph.lean` (namespace `ThreeEdge` throughout) takes a deficient
  Hall subfamily. If its union has n marks, select n+1 distinct labels.
  Record every consecutive-multiple edge and distinguish one edge per
  selected label. Every selected label has at least two multiples. Equality
  with a window endpoint is a valid exit. This requires no minimality,
  reflection, alignment split, or assumption about mark degrees.
* `Shrink.lean` partitions each residue t x_i modulo N into five bins.
  Among 5^n+1 consecutive multipliers there are two with identical bin
  vectors. Write d for their positive difference and subtract the difference
  of their quotient vectors from x, obtaining y at scale M = N - d.
  If N > 5^(n+1), then 0 < M < N and
  |N y_i - M x_i| < N/5 < M/4. Multiples of N transform exactly.
* `GraphDeficit.lean` preserves comparisons of sums of two coordinates,
  including boundary multiples. Four errors total strictly less than M.
  A strict integer comparison has slack at least one before scaling.
  This preserves order, AP equalities, boundary exits, and distinct gaps.
  Taking a least scale proves `small_model`. It need not preserve common
  divisibility or give an integer origin in the smaller window.
* `Peel.lean` proves `graph_iff`. Every possible model survives deletion.
  Conversely, at a fixed point one representative edge for each of n+1
  different lengths supplies a model. Each changing round removes at
  least one edge, so the initial edge count suffices as fuel.
* `Apex.lean` applies Hall at the floor of a real origin. Every integer
  strictly inside that window remains inside the requested real window.
  Taking any r labels from m gives a matching of size r under coverage
  at r. The upper direction imports the merged CRT obstruction directly.
* `GapThreshold.lean` packages the exact conditional result and the
  unconditional negative control `¬ GapBound 17`. The latter would
  contradict the already-proved seventeen-label failure if the same
  universal test passed one size higher.

## Two recoverable midpoints

The sharper test is `ShortTest 16` in `Midpoints.lean`. In any model,
deleting an arbitrary vertex leaves a three-term progression. Otherwise
every distinguished gap is either N or a distance to that vertex, giving
at most n lengths. Apply this twice, forbidding the first midpoint on
the second application. Code the other n−2 vertices normally. Recover
the second midpoint, then the first. A single parity bit for each sum
of endpoint quotients ensures its difference between two matching codes
is even. The midpoint error is the average of the two endpoint errors.

The bound becomes 20·5^(n−2). At n = 15 the cap falls from
152,587,890,625 to 24,414,062,500, a reduction of 84 percent. This is a finiteness theorem.
Exhaustively scanning that coordinate cube is impractical. A useful
certificate should group placements by comparisons of pair sums. The
edge checker at fixed coordinates is executable via `ThreeEdge.gaps`.
A failed gap bound would demonstrate a progression model. It would
still require a common divisibility origin to refute the original target.

## Verification and scope

The workflow in `.github/workflows/f3-edge-compression.yml` uses the
existing CRT package with Lean 4.33.1 and its locked dependencies. It
builds the imported seventeen-label theorem, checks the new modules
with warnings fatal, audits printed axioms and runs a pinned Lean4Lean
checkout over the new modules and the CRT import chain, assuming Mathlib. The exact statement uses `Erdos650Three.f3`.

The distinction between interval multipliers below 3 and the endpoint
3 appears in [van Doorn, Li and Tang, introduction](https://arxiv.org/abs/2603.28636).
The local edge formulation follows the project's FirstFailure17 solver
experiment. The compression proof uses simultaneous pigeonholing.
No historical priority claim is made.
