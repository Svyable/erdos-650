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

*Superseded by the end-pair round below: the bound is now proved in Lean.*

The open step was a bound on threaded steps: at most 6 in the (8,·) shapes and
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
e = 10, window (6, 57), Y = {22, 36}) and with 3 (the extremal case above). Both have
d : e = 7 : 10. So the bound cannot be certified from the order pattern or the ratio alone;
any certificate has to carry the exact positions of the outside marks.

**Hacks used.** Shadow, pincer and mirror as in the playbook. Two wallets: the outside marks
as two budgets charged by the steps they carry. Private ink: not used (no repeated cells
here). Mirror cut and book fold have no definition in Svyable/500 or Svyable/erdos-650 that
I could find, so I did not use them.

**What remains.** A joint charge on the two outside marks strong enough to cut 11 (9) to
6 (7). The paper bounds treat the two marks and the mirror, end and both-mark classes
separately. The scan says the true maximum is 3.

## End-pair round (Dec 23): the neck is proved

**Verdict: THEOREM.** `F3Book.window_threaded_six` proves that at most **6** steps are threaded
through the two outside marks, so `F3Book.window_pair_eight_closed` and
`F3Book.window_pair_seven_closed` give S.card ≤ 15 for all three 13-mark pair shapes. The
shape enters as hypotheses: every mark lies on the d-lattice, on the e-lattice or in Y, with
Y ⊆ {y₁, y₂}; and the two lattices share at most one mark (c ≤ 1). Getting from a deficient
family to that picture is not part of this file.

**End-pair test (falsified).** The hoped exclusion "both forward-end orientations never occur at
one mark" is false. Example, shape (8,6,1): N = 19, d = 7, e = 10, window (854, 911), integers
855..910; mark y = 864 carries the forward end 16 (880 on the e-lattice, 896 on
the d-lattice) and the forward end 18 (882 on d, 900 on e). The algebra: g ≡ 2g′ (mod d) and
2g ≡ g′ (mod e). So per mark there can be two ends, and the count has to come from elsewhere.

**The proof.** Write X, Z for the two lattices.

1. *Both marks* (`window_both_marks_two`). A step meeting y₁ and y₂ divides D = y₂ − y₁ with
   D ≤ 3g (otherwise y₁+g, y₁+2g, y₁+3g are three consecutive hits avoiding Y). So D = kg with
   k ∈ {1, 2, 3}, one step per k, and k = 1 and k = 3 together would give g = D = 3g′ ≥ N > g.
2. *One mark y* (`window_single_point_two`). A step meeting Y only at y has y − 3g ≤ x and
   y + 3g ≥ x + 3N (threading), and every other hit on a lattice. It is a forward end
   (y − g ≤ x), a backward end (y + g ≥ x + 3N) or a mirror (both y ± g hits).
   * Two forward ends lie on opposite lattices: both satisfy 4g ≥ 3N, so one lattice dividing
     both y + g, y + g′ divides |g − g′| < N/4 < N/3 ≤ X. Same for backward ends.
   * A forward and a backward end never share a mark (y ≤ x + g < x + N against
     y ≥ x + 3N − g′ > x + 2N).
   * Two mirrors lie on opposite lattices: otherwise both lattices divide |g − g′| < N, and
     c ≤ 1 forbids any common multiple δ with 2δ < 3N (it would put two common marks in the
     window).
   * **An end and a mirror never share a mark.** Forward end g, mirror f at y: f < g,
     3f ≥ 3N − g, and y + 2f is a hit of f on the lattice of y − f. If y + f and y + g share a
     lattice it divides g − f < N/3. Otherwise y − f, y + 2f, y + g lie on one lattice and
     y + f, y + 2g on the other, so both divide 2g − f = 2(g + f) − 3f, and
     2(2g − f) < 3N contradicts c ≤ 1. Backward ends are the mirror image.
   So each mark carries at most two one-mark steps: two ends of one direction, or two mirrors.
3. *Count* (`window_threaded_six`): 2 + 2 + 2 = 6 ≤ the neck (6 for (8,·), 7 for (7,6)).

**Correction to the earlier scans.** The scans [two-marks-scan.c](two-marks-scan.c),
[two-marks-categories.c](two-marks-categories.c), [two-marks-wallets.c](two-marks-wallets.c)
and [two-marks-shadow.c](two-marks-shadow.c) ran the window start only over one period of
lcm(d, e). A step g at y also needs g ∣ y, which that range does not cover, so they undercounted.
Their "at most 3", "at most 1 through both" and "same shadow 0 versus 3" figures should not be
cited. Corrected scans (Chinese remainder model: g at y is possible iff gcd(g, d) divides
y mod d and gcd(g, e) divides y mod e, with joint compatibility):
[two-marks-exact.c](two-marks-exact.c), N ≤ 30, 11 047 windows: at most 3 threaded steps in
every shape; [two-marks-per-mark.c](two-marks-per-mark.c), N ≤ 62: at most 2 one-mark steps at
any mark, and the end-plus-mirror combination never occurs, matching step 2. These scans are
evidence only; the Lean proof does not use them.

## Shape round (Dec 23): no shape hypotheses, no 13-mark pair

**Verdict: THEOREM.** `F3Book.window_pair_twelve`: in a deficient family of at most 16 steps
(exact real open window), two distinct selected rows cover at most **12** marks. The only
hypotheses are the window, deficiency and the size bound; the pair picture is derived.

1. *Deriving the picture* (`window_pair_cap_common`). Take Y to be the marks off both rows.
   Deficiency gives |M| ≤ 15, so a union of 13 leaves |Y| ≤ 2, and "at most one common mark"
   is the intersection bound. The threaded count scales with |Y|: none for |Y| = 0
   (`threaded_meets`), at most 2 for |Y| = 1, at most 6 for |Y| = 2. With the half counts
   (8 hits: 5, 7 hits: 4, 5 or 6 hits: 3) and the step N, two rows sharing at most one mark
   cover at most 12 marks. This covers (8,6), (8,5), (7,6) and also (7,7) with one common mark,
   the case of [SEVEN-SEAM.md](SEVEN-SEAM.md) and [SMALL-SEVEN-SEAM.md](SMALL-SEVEN-SEAM.md).
2. *Pair cap* (`window_two_eight`, `window_pair_cap`). Two eight-hit rows coincide by the eight-hit
   minimum ([TWO-EIGHT-HIT-ROWS.md](TWO-EIGHT-HIT-ROWS.md)). So two distinct rows cover at most 13
   marks ([TWO-ANCHOR.md](TWO-ANCHOR.md)), and 13 only as eight and seven hits sharing two marks.
3. *The (8,7) pair* (`window_pair_eight_seven`), the shape of
   [THIRTEEN-MARK-SEAM.md](THIRTEEN-MARK-SEAM.md). Here d < e, N ≤ 3d and 6e < 3N. If
   δ = kd = je > 0 then k ≥ 4 (k ≤ 3 forces e ∈ {2d, 3d, 3d/2} or e = d, all impossible), so
   3δ ≥ 12d ≥ 4N. The one-mark argument only ever uses common multiples below 4N/3 (|g − g′| for
   two mirrors, 2g − f for an end and a mirror), so it still gives 2 per mark and 6 in all. The
   eight-hit row absorbs N: 2g/d = 6 means g = 3d ≥ N, so g = N. Hence at most 5 + 4 + 3|Y|
   steps, against at least 14 + |Y| needed.

In Lean the old `common` hypothesis of the one-mark bound is now derived from the weaker
condition "no common multiple δ with 3δ < 4N"; the public statements are unchanged.

**What remains.** This removes every two-row configuration with 13 or more marks. The Book proof
still needs the regime where no two rows cover 13 marks, in particular families whose rows all
have at most six hits.

## After the shape round: where the two-row method stops (Dec 23)

**Verdict: EXACT WALL.** Nothing new is proved here. This section records why the
two-row tools give no further cut once `window_pair_twelve` is in.

* If every row has at most six hits, then any two rows cover at most 12 marks
  trivially. So `window_pair_twelve` and the threaded-step bounds give no information
  in that regime.
* Take any row with h hits as the anchor, with t outside marks. Deficiency needs
  q ≥ h + t + 1. The off-pair ledger allows q ≤ (slots) + C(t,2) + 1. A six-hit
  anchor has 3N ≤ 7d, so its slots k = 2f/d are among 2, 3, 4. At h = 6 the ledger
  closes t ≤ 4 (3 + 6 + 1 = 10 against 11), but from t = 5 on the capacity is larger
  (14 against 12). Deficiency allows t up to 9, so a single anchor cannot close h ≤ 6.
* With an eight-hit row the written note EIGHT-HITS.md already leaves (q, t) = (16, 7).
  The pair cap only says every other row has at most 4 hits off the anchor. That
  constrains the rows that use few off pairs, but the ledger
  2(q − C) ≤ C(t,2) − v + p + b needs rows that use few pairs to be scarce. So the cap
  points the wrong way and doesn't close the case.

**What the next step needs.** An invariant that sees three or more rows at once, not
one anchor and not one pair. The middle-band triple extraction (MIDDLE-BAND.md) and the
crossed-corner count (FOUR-CORNER.md) are the existing candidates. Both are written or
scanned only, with no Lean.
