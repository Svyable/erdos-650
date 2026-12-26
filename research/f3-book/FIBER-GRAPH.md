# Difference classes: sixteen one-hit steps are never deficient

Status: **Lean theorem** ([FiberGraph.lean](FiberGraph.lean), replayed by `f3-fiber-graph.yml`,
18 declarations, standard axioms only, no `sorry`, one kernel-evaluated Boolean table). It is a
regime of the first-failure proof at 17, not the full window theorem: steps with two or more
middle hits are not covered here.

## Statement

Fix `N ≥ 1`, a real `x ≥ 1`, a family `S` of distinct steps `1 ≤ d ≤ N`, and let `M` be the set
of all their multiples in the open window `(x, x + 3N)`.

**Theorem** (`window_one_mid_sixteen`). If `|S| ≤ 16` and every step has exactly one multiple
in the middle band `(x + N, x + 2N]`, then `|M| ≥ |S|`.

The aligned step `N` with middle hit `x + 2N` is allowed. The bound 16 is sharp for this
regime: the 17-step witness recorded in the pure-three notes (credited there to Lemm) has
exactly three multiples per step, so one middle hit each, and is deficient.

It follows from an abstract statement, which is Section 1 of the
[pure-three write-up](../f3-pure-three-threshold/README.md) for every `q ≤ 16` at once.

**Theorem** (`fiber_sixteen`). Let `E ⊆ L × R` be finite, with every element of `L` below every
element of `R`, the difference `y − x` injective on `E`, and every sum `x + y` in `T`. If
`|E| ≤ 16`, then `|L| + |T| + |R| ≥ |E|`.

The window reduction is the one in [MIDDLE-BAND.md](MIDDLE-BAND.md): a step `d` with one middle
hit `b` has `b − d` in the left band and `b + d` in the right band, except the aligned step;
the cell `(b − d, b + d)` has sum `2b` and difference `2d`. The aligned step is dropped
together with its middle hit `x + 2N`, which no other one-hit step uses: if `d < N` had middle
hit `x + 2N`, then `x + 2N − d` would be a second middle hit. That costs one step and saves one
mark, so the abstract theorem applies to the rest.

This replaces Sections 3 to 5 of the pure-three write-up (fiber overlaps, translate rigidity,
seven residual profiles and the rank certificate) with one counting argument.

## The proof

Write `q = |E|`, `l = |L|`, `m = |T|`, `r = |R|` and `h = lr − q`, the number of unused cells
of `L × R`. Suppose `l + m + r < q ≤ 16`. The three pair capacities `q ≤ lm, mr, lr` hold,
since `(x, x + y)`, `(x + y, y)` and `(x, y)` each determine the cell.

**Difference classes.** For a difference `δ`, the *rows* of the class are the `a ∈ L` with
`a + δ ∈ R`; let `n_δ` be their number and `s_δ ≤ 1` the number of selected cells of
difference `δ`. Every cell of `L × R` lies in exactly one class, so `Σ n_δ = lr` and
`Σ s_δ = q`, hence `Σ (n_δ − s_δ) = h`.

**The class graph.** Join rows `x < u` of class `δ` when both crossed cells `(x, u + δ)` and
`(u, x + δ)` are selected; let `c_δ` be the number of edges. If `(x, y)` and `(u, v)` are
distinct selected cells with `x + y = u + v`, then `x ≠ u`, and with `δ = v − x` they are
exactly the crossed cells of the pair `{x, u}` in class `δ`. So the number `Q` of ordered
equal-sum pairs satisfies `Q ≤ 2 Σ c_δ`.

**A lower bound for `Q`.** Split `E` by sum: with `k_s` cells of sum `s`, `Q = Σ k_s(k_s − 1)`,
and `k(k − 1) ≥ 2tk − t(t + 1)` for all integers `k, t`. So `Q ≥ K := 2tq − m t(t + 1)` for
every `t`; we take `t = ⌊q/m⌋`, where this is the balanced (convexity) value.

**Bounds inside one class.** Fix `δ` and write `n, s, c`.

1. *Lengths are distinct.* If edges `{x, u}` and `{x', u'}` have `u − x = u' − x'`, the cells
   `(x, u + δ)` and `(x', u' + δ)` have the same difference, so the edges coincide.
2. `2c + s ≤ q`. The crossed cells of an edge `x < u` have differences `δ + (u − x)` and
   `δ − (u − x)`; over all edges these `2c` cells are distinct, and none has difference `δ`.
3. `2c + n ≤ n²`, since edges are pairs of rows.
4. *A complete class has `c ≤ m`.* Edge sums `x + u + δ` lie in `T`. Two edges with the same
   sum are nested, `x < x' < u' < u`; if every row pair is an edge, the gap pairs `{x, x'}` and
   `{u', u}` are edges of equal length, against 1. So the sums are distinct.
5. *Five rows give `c ≤ m + 2`.* Call an edge *inner* if another edge with the same sum starts
   further left. Sums are distinct off the inner edges, so `c ≤ m + #inner`. With rows
   `a₀ < … < a₄`, equal-sum edges are nested quadruples, one per omitted row:
   `a₁ + a₄ = a₂ + a₃`, `a₀ + a₄ = a₂ + a₃`, `a₀ + a₄ = a₁ + a₃`, `a₀ + a₄ = a₁ + a₂`,
   `a₀ + a₃ = a₁ + a₂`. The middle three exclude each other. Three inner edges would need the
   first, the last and one middle relation; the second and fourth contradict the first and
   last, and the third makes the rows an arithmetic progression, in which the outer edges
   `{a₁, a₄}` and `{a₀, a₃}` have the same length, against 1.

**The table.** Over all 53 profiles `(q, l, m, r)` with `l + m + r < q ≤ 16` and the pair
capacities, and every `(n, s, c)` with `n ≤ min(l, r)`, `s ≤ min(1, n)` and bounds 2 to 5, the
kernel checks

    2c·h + min(1, n − s) ≤ K·(n − s),    c ≤ 8·min(1, n − s),    K ≥ 1.

Summing the first over all classes gives `2h Σ c + Σ min(1, n − s) ≤ K h ≤ Q h ≤ 2h Σ c`, so
every class has `n = s`. Then the second gives `Σ c = 0`, hence `K ≤ Q = 0`, a contradiction.

Each bound is needed: without bound 5 the table fails at `(16, 5, 4, 6)`, `(16, 6, 3, 6)` and
`(16, 6, 4, 5)`, and without bound 2, 3 or 4 it fails at other profiles. The `n = 4` refinement, overlap caps and translate rigidity of
the pure-three write-up are not used.

## Lean declarations

* `sort_five`, `three_nested`: five naturals in order; three nested equal-sum quadruples among
  them force two equal-length outer pairs (bound 5's case split, by `omega`).
* `fiber_length`, `fiber_cells`, `fiber_edges_le`, `fiber_complete`, `fiber_inner`,
  `fiber_complete_inner`, `fiber_five_inner`, `fiber_single`, `fiber_rows_le`: bounds 1 to 5
  and the row and cell facts for one class.
* `fiber_collisions`, `fiber_pairs_le`, `fiber_cells_sum`, `fiber_rows_sum`: the counts over all
  classes.
* `fiber_sixteen`: the abstract theorem.
* `window_center_sixteen`: at most 16 center-single steps in the window.
* `window_one_mid_sixteen`: the window theorem above.

Replay: concatenate `WindowAnchor.lean` (without its axiom prints), `MiddleBand.lean` (without
its import and prints) and `FiberGraph.lean` (without its import), then run
`lake env lean -DwarningAsError=true` against Mathlib `0df444a3`.

## Credits

The sum–difference crossing (equal-sum pairs cross to equal-difference pairs) and the band
reduction are from the pure-three write-up and MIDDLE-BAND.md. Bound 1 is the distinct-difference
(Sidon, Golomb ruler) argument; the lower bound for `Q` is the convexity count behind
Cauchy–Schwarz; deficiency is Hall's condition. What is new here is organising the crossed
pairs by the difference class of their crossed cells, which makes each class a graph with
distinct edge lengths and reduces everything to the per-class bounds above.

## What remains for the first failure at 17

Families with at least one step having two or more middle hits. MIDDLE-BAND.md gives the
overlap budget for that case; PR 487 on Svyable/500 handles several mixed configurations
(rectangles, thirteen singles with two doubles).
