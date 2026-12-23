# Two outside marks: the eight-hit minimum and the pair ledger

Upper/lower-bound strategy and research direction by **Sven Hardy Benson (Svyable)**.

Setting: the exact real open window of `WindowAnchor.lean`. S is a set of q ≤ 16
steps at most N, M is the union of their multiples strictly inside (x, x + 3N),
and |M| < q. The [single-anchor residual](THIRTEEN-MARK-SEAM.md) leaves pairs of
rows d, e whose hits cover 13 marks, with two more marks Y = {y₁, y₂} outside
both lattices, so |M| = 15 and q = 16. The shapes are (8,6) with one common
mark, (8,5) and (7,6) with none.

## What the [Lean source](TwoMarks.lean) proves

**Eight-hit minimum** (`F3Book.window_eight_minimum`). If a selected row d has
eight hits, then d ≤ f for every selected step f.

*Proof.* Suppose f < d. Each of the seven gaps between consecutive d-hits holds
an f-multiple, and none is a d-multiple, so |M| ≥ 8 + 7 = 15. Hence |M| = 15,
q = 16, and every mark lies on the d-lattice or the f-lattice. A step g < N has
three consecutive hits u, u+g, u+2g, two of which share a lattice, so d ∣ 2g or
f ∣ 2g. Since N ≤ 3d and N ≤ 3f, each lattice admits at most six such g
(k = 2g/d ∈ {1,…,6}). Adding g = N leaves at most 13 < 16 steps. ∎

**Pair ledger** (`F3Book.window_pair_ledger`). If every mark is on the d-lattice,
on the e-lattice or in a finite set Y, then every step is

* half-commensurate (d ∣ 2g or e ∣ 2g),
* equal to N, or
* *threaded* through Y: every three consecutive hits meet Y (`F3Book.Threaded`).

A threaded step below N divides a mark of Y (`F3Book.threaded_meets`).

**Half-commensurate counts.**

| Row | Steps with row ∣ 2g at most | Declaration |
| --- | --- | --- |
| any selected step | 6 | `window_half_six` |
| eight hits | 5 (2g/d ∈ {2,…,6}) | `window_half_eight` |
| seven hits | 4 (2g/d ∈ {2,…,5}) | `window_half_seven` |
| five or six hits | 3 | `window_half_five_six` |

**Exact wall** (`window_pair_wall_eight`, `window_pair_wall_seven`).

* Shapes (8,5) and (8,6): q ≤ 9 + #threaded, so a deficient family needs at
  least **7** steps threaded through the two outside marks.
* Shape (7,6): q ≤ 8 + #threaded, so it needs at least **8**.

## What remains

The open step is a bound on threaded steps: at most 6 in the (8,·) shapes and
at most 7 in (7,6). That would close all three 13-mark pairs, and with them the
two-outside-marks step.

Exploratory scan (C, [two-marks-scan.c](two-marks-scan.c), integer windows,
N ≤ 45, shapes 861/850/760): at most 3 steps pass through Y in any one
configuration, and at most 7 steps fit in total. Smaller scans (N ≤ 55) agree.
This is evidence, not a proof.

Structure seen on paper, not yet formalized:

* a step through both outside marks divides y₂ − y₁ with quotient at most 3,
  so there are at most three such steps;
* a step through one outside mark has at most five hits, and with four or five
  hits its lattice partner divides 3g;
* by the Chinese remainder theorem each position of y among a step's hits holds
  at most two steps, because lcm(d, e) > 2N/3 when e does not divide d.

Adding these per-category bounds gives 18 to 20, short of the 15 needed. A joint
argument over the two outside marks is the missing piece.
