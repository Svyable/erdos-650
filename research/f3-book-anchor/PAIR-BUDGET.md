# Nine-hit anchor: the exterior pair budget

Scope: an open real window `(a,a+3N)`, distinct positive integer steps
at most `N`, at most fifteen union marks, and a step `f` with exactly
nine hits. A pure row here means **exactly three hits**, not a chosen
triple from a longer row. The aligned two-hit row is not pure.

Put `x` for the number of ordinary pure rows with two marks off the
anchor, and `y` for those with three. The anchor occupies nine marks, so
`l+m+r <= 6`, where the three counts are for the off-anchor marks in
the three bands of length `N`. Band boundaries are assigned to the
band on the left. Every pure row has one mark in each band: a half-open
band of length `N` contains a multiple of every step at most `N`; if
the final boundary removes that multiple, then the step is `N` and the
window is aligned, giving two hits rather than three.

## The cut

* The nine-hit anchor gives `8f < 3N <= 10f`. Three hits at step `d`
  give `3N <= 4d`. So the pure steps fit in an interval of diameter
  at most `N/4 < f`. If two marks of one such row lie on the anchor,
  then `f | 2d` and the only possibilities are `d = 3f` or `2d = 5f`.
  The former has all marks on the anchor. The latter has both endpoints
  on the anchor and one exterior center `b` with `f | 2b`.
  Write `full, half` for the presence bits of these exceptional steps.
* A triple using exterior endpoints and an anchor midpoint belongs to
  a matching: fixing either endpoint, two anchor centers would change
  the step by at least `f`. This gives capacity `min(l,r)`.
* A triple using an exterior left endpoint and exterior center, with
  right endpoint on the anchor, has at most one choice for fixed
  center (step changes by at least `f)), and at most two for fixed
  left endpoint (twice the step changes by increments of at least
  `f`, over a range strictly narrower than `2f`). The mirror is
  identical. If the exceptional center `b` exists, neither type
  can be centered there: `f | 2b` makes a reflected endpoint an
  anchor mark whenever its opposite endpoint is an anchor mark.
  Thus `x <= min(l,r)+min(m-half,2l)+min(m-half,2r)`.
* Each two-exterior row uses one exterior cross-band pair; each
  three-exterior row uses three. A pair determines the step from
  its two bands (gap for adjacent bands, half-gap for outer bands).
  Hence different rows cannot spend the same pair, giving
  `x+3y <= lm+lr+mr`.

The kernel-checked ledger gives `x+y+half+full <= 9`. Equality forces
the full exception and two all-exterior triples. The exterior profile
must be `(2,2,2)` without the half exception, or `(1,3,2)` or
`(2,3,1)` with it. In each equality profile **every exterior pair
is spent**; all three profiles are feasible in the relaxed ledger.
Those arithmetic controls do not show that the profiles occur in a
window.

## Separate the outer budget: nine is impossible

Write `outer` for ordinary triples with exterior endpoints and an
anchor midpoint. The outer pairs alone give `outer+y <= l*r`, since
each all-exterior triple needs an outer pair as well.

* In either half-exception profile, the two all-exterior triples
  spend both outer pairs. But five two-exterior triples need an outer
  pair: the left-middle and middle-right capacities sum to only four.
* In the remaining `(2,2,2)` profile, the two anchor-centered pairs
  form a matching on the four outer marks. The all-exterior triples
  must use the complementary matching. Rename right endpoints so the
  anchor pairs are `(a1,b1),(a2,b2)` with centers `c1,c2`. If the
  crossed pairs have steps `d1=(b2-a1)/2` and `d2=(b1-a2)/2`,
  then **`d1-d2 = c2-c1`**. Equal centers give the same step.
  Distinct anchor centers differ by at least `f`, but the two pure
  steps differ by less than `f`. Both cases are impossible.

Therefore **at most eight pure rows** coexist with a nine-hit anchor
on at most fifteen union marks. A sixteen-label obstruction needs at
least eight nonpure rows.

`NineHitPairBudget.lean` checks the two ledgers, the crossed-matching
contradiction, ratio restriction, spacing, and the conditional
eight-cap with its final rectangle premise explicit. The application
to actual real windows above is still written, not a Lean import.
This cut does not close the eight-nonpure branch or replace the
existing case-split first-failure theorem.
