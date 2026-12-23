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

## Pincer round (Dec 23)

**Neck.** `F3Book.window_pair_neck_eight` and `F3Book.window_pair_neck_seven` state the one
missing implication in Lean: if every family of steps threaded through Y has at most 6
(resp. 7) members, the pair carries at most 15 steps, contradicting q = 16. The neck enters
as a hypothesis; nothing here proves it.

**Shadow.** For a step g threaded through one outside mark y and no other, the hit pattern is
forced (letters: X, Z the two lattices, X ≠ Z):

* y strictly inside the hit list: the hits y − g and y + g lie on opposite lattices
  (a *mirror* step). Patterns X y Z, X y Z X, X Z y X, X Z y X Z.
* y at an end (three hits only): y, y ± g, y ± 2g with y ± g and y ± 2g on opposite lattices
  (an *end* step). Four or more hits never put y at an end.
* five hits force both d ∣ 3g and e ∣ 3g.

Write L = lcm(d, e). The pair has c common marks, so L ≥ 3N when c = 0 (shapes (8,5), (7,6))
and L ≥ 3N/2 when c = 1 (shape (8,6)).

* Two mirror steps at one y with the same orientation differ by a multiple of L, so there is
  at most one. With opposite orientations L divides g + g′ < 2N, impossible when c = 0.
* Two end steps at one y with the same orientation differ by a multiple of
  lcm(X, Z/gcd(Z,2)) ≥ N/3 > N/4, so there is at most one per orientation. Forward and
  backward ends exclude each other (y < x + N against y > x + 2N).
* A step through both marks divides y₂ − y₁ with quotient at most 3.

These paper bounds give at most 11 threaded steps (9 when c = 0), against the 6 or 7 needed.

**Lower jaw (finite evidence).** [two-marks-categories.c](two-marks-categories.c), full phase
period A < de + 3N, N ≤ 50, 276 828 pair configurations: at most 3 threaded steps, at most 2
at one outside mark, at most 1 through both. Extremal case: N = 37, window (144, 255),
d = 14, e = 20, Y = {192, 216}, threaded steps 24, 32, 36.
[two-marks-wallets.c](two-marks-wallets.c), N ≤ 40: steps with every hit in P ∪ Q ∪ Y never
exceed 7 in total (at most 5 avoid Y), far below 16.

**Same shadow, opposite outcome.** [two-marks-shadow.c](two-marks-shadow.c): the mark-order
word DEDEDyDEDyEDDED (outside marks placed) occurs with 0 threaded steps (N = 17, d = 7,
e = 10, window (6, 56), Y = {22, 36}) and with 3 (the extremal case above). Both have
d : e = 7 : 10. So the bound cannot be certified from the order pattern or the ratio alone;
any certificate has to carry the exact positions of the outside marks.

**Hacks used.** Shadow, pincer and mirror as in the playbook. Two wallets: the outside marks
as two budgets charged by the steps they carry. Private ink: not used (no repeated cells
here). Mirror cut and book fold have no definition in Svyable/500 or Svyable/erdos-650 that
I could find, so I did not use them.

**What remains.** A joint charge on the two outside marks strong enough to cut 11 (9) to
6 (7). The paper bounds treat the two marks and the mirror, end and both-mark classes
separately. The scan says the true maximum is 3.
