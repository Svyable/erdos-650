# Open 3N windows and the six outside marks

Upper/lower-bound strategy and research direction by **Sven Hardy Benson (Svyable)**.

Let S be a set of q ≤ 16 distinct positive steps at most N. Let M be the
union of their multiples strictly in (x, x + 3N), with real x ≥ 1. Suppose
|M| < q. Fix **any** selected step d. Write h for its number of hits
and t for the remaining marks, so h + t < q.

**Row theorem.** The following upper bounds hold for every selected row.

| Number of steps q | Hits h at most |
| --- | --- |
| 1 through 12 | 5 |
| 13 | 6 |
| 14 | 7 |
| 15 or 16 | 8 |

Eight hits force exactly q − 1 marks. At q = 15 they also force all four
steps d, 2d, 5d/2, N, with 5d/2 an integer strictly below N.

The [Lean source](WindowAnchor.lean) proves these statements as
F3Book.window_row_bounds and F3Book.window_six_slots. The central step
is the impossibility of fitting twelve distinct steps on six outside marks.
It combines the triangle-free bound with parity on two triples. This is
a structural reduction toward a search-free threshold proof.

## First reduction to nine hits


Take an integer A with |A − x| < 1. Every integer strictly between A
and A + 3N lies in the original window. Counting consecutive multiples gives

    3N ≤ (h + 1)d ≤ (16 − t)d.

A row f in this smaller window has at least three hits unless f = N
and N divides A. Allow one exception for this row, only if selected.

**Decode a step from a pair.** For each pair of outside marks with gap g,
return g/2 if d divides g or g > N, and return g otherwise. Integer
division is harmless because every doubled gap used below is even.

Consider f with d not dividing f. Two consecutive hits cannot both be
on the lattice. Adjacent outside hits decode to f. Without such a pair,
four consecutive hits must alternate. The two on-lattice hits show that
d divides 2f, so the two outside hits decode to f as well. With only
three hits, 3N ≤ 4f. The pattern outside–inside–outside still decodes to
f because 2f > N. Only inside–outside–inside can escape, and then d divides 2f.

Thus every step beyond the pair images and the exception occupies a slot
k = 2f/d. This integer satisfies 2 ≤ k ≤ 2N/d. An odd slot also requires
3N ≤ 2kd. In particular k = 1 is impossible. Counting the possible slots gives

| Range of 3N/d | Slots sufficient to cover the remaining steps |
| --- | --- |
| ≤ 6 | 2, 3, 4 |
| (6, 10] | 2, 4, 5, 6 |
| (10, 11] | 2, 4, 6, 7 |
| (11, 12] | 2, 4, 6, 7, 8 |
| (12, 13] | 2 through 8 |
| (13, 16] | 2 through 10 |

Assume h ≥ 9. Then t ≤ 6. For t = 0, 1, 2, 3, 4 the bound
|S| ≤ binom(t,2) + slots + 1 gives at most 10, 10, 11, 11, 12
respectively. At t = 0 the first inequality alone ties the required 10.
Equality would force h = 9, hence 3N ≤ 10d and at most four slots,
a contradiction. Each other bound falls short of 10 + t.

At t = 5 at most four slots remain. Hence 15 ≤ |S| ≤ 10 + 4 + 1 = 15.
This forces h = 9 and uses the exception, so N belongs to S and N divides A.

**The exceptional row pays for itself.** If N ≤ 3d, slot 6 is either
unavailable or already represents N. The shorter range N ≤ 2d has only
three slots to begin with. In either case four slots including the
exception suffice.

Suppose instead 3d < N. Since 3N ≤ 10d, we have N < 4d, so d does not
divide N. Neither A + N nor A + 2N lies on the lattice. Indeed, if
A + iN were on it for i = 1 or 2, the ten consecutive lattice points

    A + i(N − 3d) + jd,    j = 0, …, 9

would all lie strictly between A and A + 3N. This contradicts h = 9.
The two outside marks are a pair of gap N, which decodes to N itself.
Again at most ten pairs and four slots cover the rows, contradicting 15.

Only t = 6 remains, forcing h = 9 and |S| = 16. ∎

[Lean proof](WindowAnchor.lean) — F3Book.window_no_ten,
F3Book.window_boundary and F3Book.window_fifteen. The declarations use the
exact real-window union. No maximal-row hypothesis is needed.

## Six marks cannot pay for twelve rows

**Theorem (F3Book.window_no_nine).** Every selected row has at most eight hits.

Assume nine hits. We now have sixteen steps, six outside marks, and
8d < 3N ≤ 10d. Set aside at most four steps

    d, 2d, 5d/2, min(3d,N).

For an odd d the Lean set uses integer division, which can only discard
an extra step. Every remaining step f has an outside pair of one of two kinds.

* Red pairs are consecutive hits a,b with b−a = f and d not dividing f.
* Blue pairs have b−a = 2f and midpoint on the anchor lattice. Either
  2f = 3d or 4f ≥ 3N with d not dividing 2f.

This follows from the decoder above, keeping the actual endpoints and
the midpoint in the alternating case. If d divides 2f, the only possible
unreserved half-multiple is 3d/2. The aligned N-row is covered as above.

### Why every red gap is at least N/2

At least twelve distinct steps must be represented among fifteen pairs.
Consequently, for any subset T of the outside marks, at least
binom(|T|,2) − 3 distinct unreserved steps need pairs inside T.

Suppose 2f < N and d does not divide 2f. Every three consecutive f-hits
contain at least two outside marks. There are at least six hits. Also
3N ≤ 10f by the ten-hit exclusion. Five outside f-multiples would require
seven represented steps g, yet f divides 2g and 2g ≤ 2N, giving at most
six possibilities.

Take four outside marks from the first six f-hits. If 5f ≤ 2N there are
at least seven hits. The first and seventh must be on the lattice, since
the other six already supply four outside marks. The fourth must also be
on it, since hits 2, 3, 5, 6 are outside. Thus d divides 3f. The bounds
8d < 3N ≤ 10d and 3N ≤ 10f force 3f = 4d (the alternative f = d is
excluded), hence 5f = 2N. The four marks then span at most 4f.

In either case 5f ≥ 2N and a representing pair among the four has gap
kf with k ≤ 4. Only g = f or 2f is possible outside the reserved set.
Indeed a doubled gap f would require d dividing f. A gap 3f is above N
and below 3N/2, so it must be a doubled gap divisible by d, necessarily
4d, representing the reserved step 2d. This leaves two steps for six
pairs, losing four. Contradiction. Finally d dividing 2f precludes two
consecutive outside hits by parity. This proves the red gap bound.

### The graph obstruction

Choose one pair per unreserved step. Red edges form a simple triangle-free
graph. Three points joined pairwise would have successive gaps at least
N/2 and total gap at most N, repeating the same step N/2.

Blue edges form a matching. At a common endpoint z, divisibility of 2z
by d is equivalent to divisibility of 2f by d. Thus the special blue step
3d/2 cannot meet any other blue step. Two ordinary blue edges meeting at
z must point the same way, since their lengths sum to at least 3N.
Their midpoints are multiples of d at distance at most N/4 < d, so coincide.
Red and blue edges are disjoint because an ordinary blue gap exceeds N
and the special blue gap is divisible by d.

Let D be the maximum red degree. The D neighbors of a maximizing vertex
are independent, so every red edge touches the other 6−D vertices. There
are at most D(6−D) ≤ 9 red edges and at most three blue edges. Twelve
requires equality throughout. Then D = 3 and every vertex has red degree
three, forcing the complete bipartite graph on two triples. The blue
matching would have to cover each triple internally. Three is odd. ∎

## Six, seven and eight hits

Once nine hits are excluded, 3N ≤ 9f for every selected step f whenever
there is a mark. Consider an anchor d with h ≥ 6. Its span gives 5d < 3N.
The decoder now needs only the following reserved steps.

| Anchor range | Reserved steps |
| --- | --- |
| 2d ≥ N | d, 3d/2, N |
| 2d < N and 5d > 2N | d, 2d, N |
| 5d ≤ 2N | d, 2d, 5d/2, N |

As before, integer division may reserve an extra label. The last range
requires h ≥ 7 by the span inequality. Thus at most h − 3 steps are
reserved. There must be at least t + 4 distinct represented steps.

**At least six outside marks.** For t ≤ 4 there are too few pairs. At
t = 5 we need at least nine of the ten pairs. A red gap f below N/2
would force four outside multiples of f among its first six hits, as
before. For any step g represented by a pair among these four, f divides
2g. Since g < N ≤ 3f, the quotient is at most five. It cannot be one.
The gap would have to be f = 2g, too small for an ordinary blue pair,
and a special blue pair would require d to divide f. Only four distinct
steps can use these six pairs, losing at least two. Hence every red gap
is at least N/2. The graph argument on five vertices permits at most
six red edges and two blue edges. This contradicts nine.

**Six outside marks at seven or eight hits.** Now 2d < N ≤ 3d. Set
aside just the selected labels satisfying f = d, f = 2d, 2f = 5d, or
f = N. If twelve other labels remain, the six-mark argument applies
again. In the small-gap calculation the inequality 2d < 3f follows
from 2d < N ≤ 3f. For a gap 3f divisible by d, the possibility 3f = 3d
is excluded because f = d is reserved. The same graph contradiction
leaves at most eleven unreserved labels. Thus sixteen labels require
at least seven outside marks. Fifteen labels with six outside marks
require all four reserved labels to be distinct and present. In
particular d is even and 5d/2 < N.

The table follows by adding the outside marks to the anchor hits.
The remaining eight-hit possibilities are (q,t) = (15,6) and (16,7).
Families whose longest row has at most seven hits also remain for a
search-free proof. The [certificate proof](../f3-kernel-trees/FirstFailure.lean)
establishes the full first-failure threshold separately.
