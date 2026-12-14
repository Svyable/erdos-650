# Uniform matching in open intervals of length 3N

Take any m-element set of labels in [1,N] and a real x ≥ 1. Match distinct
labels to distinct multiples inside the open interval (x,x+3N). Write f₃(m)
for the largest universally guaranteed matching size.

| Checked theorem | Range | Conclusion |
| --- | --- | --- |
| [f3_square_ten](Matching.lean) | m ≥ 9 | 10m ≤ f₃(m)² + 11 |
| [f3_power](Power.lean) | m ≥ 6 | 6424(m−1)⁶ ≤ f₃(m)¹¹ |

The first improves the elementary leading constant in [ThreeGap](../THREEGAP.md).
The second makes the arithmetic-projection argument quantitative. Both
hold on the same input, so take the larger rounded lower bound.

| Labels | Square-root bound | Projection bound |
| ---: | ---: | ---: |
| 100 | 32 | 28 |
| 1,000 | 100 | 97 |
| 10,000 | 317 | 338 |
| 1,000,000 | 3,163 | 4,159 |

The last entry is also a direct Lean proof of `Good 1000000 4159`.

## Why the power bound holds

[PathCount](PathCount.lean) and [Projection](Projection.lean) formalize the
three-projection method of [Katz and Tao, §3](https://arxiv.org/abs/math/9906097).
Keep the separate sizes of the first, last and middle pools A, B, C.
With q distinct steps the resulting estimate is

    q⁶ ≤ (|A| |B|)⁴ |C|³.

The proof counts pairs of progressions with a common first point, forming
a set V with q² ≤ |A| |V|. On V, the three projections are the pair of
midpoints, the pair of last points, and the first midpoint together with
the second last point. Count paths of three successive equalities of these
projections. Cauchy–Schwarz with inverse fiber sizes gives the exact lower
bound |V|⁴ / (|C|³ |B|³) when the pools are nonempty. A path is determined
by its initial vertex, the common first point at the third vertex and
the first last point at the fourth vertex. Hence at most |V| |A| |B|
paths exist. Eliminating |V| gives the estimate.

Apply this twice to the bands of cardinalities L, M, R described below.
The first cut uses pools of sizes L, ≤ M+R, M and the second uses
≤ L+M, R, M. Thus for g = L+M+R and X = min(L(M+R),(L+M)R),

    q⁶ ≤ X⁴ M³,       4X + M² ≤ g².

The [weighted polynomial inequality](Optimize.lean) gives
11¹¹ X⁸ M⁶ ≤ 6912(4X+M²)¹¹. The remainder factors as (3X−2M²)²
times a polynomial with nonnegative coefficients. Since 6912·6424² ≤ 11¹¹,
we get 6424 q⁶ ≤ g¹¹. This integer constant rounds down the real
optimization threshold 6424.7747… for these two inequalities.

Only the endpoint label N may be lost. Hence a subset of size s with g
neighbors satisfies 6424(s−1)⁶ ≤ g¹¹. At any deficient Hall subset,
g ≤ s−1, so (m−1)g ≤ (s−1)(g+m−s). Raising to the sixth power and
using g ≤ g+m−s transfers the same constant to the padded Hall bound.

The [earlier repo note](https://github.com/Svyable/erdos-650/tree/bfc8a771e4aab19f3aedba6b7496f86d72a370a4/research/f3-lemm-seventeen)
suggested the asymptotic Katz–Tao transfer. The separate pool sizes,
two-cut optimization and full Lean matching proof are the focus here.
[Farnamfar](https://arxiv.org/abs/2611.19594) reports a stronger
sum-difference exponent via entropy certificates. This proof uses the
classical 11/6 exponent. The exact matching law and priority remain open.

## Why the square-root constant improves

Fix a Hall subset. Round x down to k and retain just the integers strictly
between k and k+3N. Let g be the size of their neighborhood and L, M, R
the numbers in the three consecutive bands of width N, assigning internal
cut points to the band on their left. Discard the label N if present,
leaving q labels. Across each of the two cuts every remaining label
gives a pair of consecutive multiples straddling it. Each pair recovers
its label by subtraction. Reflection across the middle endpoint gives
another multiple inside the window, by the existing Regular construction.

At step j, starting with j=0, take the least remaining left point u and
the greatest remaining right point v. A middle point z adjacent to both
with 2z < u+v reflects to 2z−v, a previously removed left point.
If 2z > u+v it reflects to 2z−u on the removed right. Both maps are
injective and at most one z gives equality. Thus the two degrees sum to
at most M+2j+1. Delete u,v and repeat. Counting the two remaining
rectangles after t steps yields

    2q + tM ≤ (L+R)M + t².

Choose t = min(⌊M/2⌋,L,R). In the first case 8q ≤ 4gM−5M²+1.
Completing the square and rounding gives 10q ≤ g²+1. Otherwise use
q ≤ tM and 2t ≤ M in the same inequality. Restoring the discarded
label costs at most 10, so every subset of size s satisfies 10s ≤ g²+11.

For target size r ≤ m with (r−1)²+11 < 10m, failure of the padded Hall
inequality would give g+(m−s) ≤ r−1. Since then s > g ≥ 1, the local
bound forces g ≥ 10. Squaring the preceding inequality gives a
contradiction. Adding m−r common dummy options and discarding them after
Hall produces actual distinct representatives. The proof treats the
empty subset separately and retains both strict interval endpoints.

## Replay

Use Lean 4.36.0 with Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From that checkout, with
dependencies cached, run `lake env bash /path/to/research/f3-square-ten/check.sh`.
The script compares the definitions against F3Nine, compiles the two
existing geometry modules and the new files, checks the axiom lists and
replays the exported terms through the Lean kernel and Lean4Lean.
This is the 3N variant of [Erdős 650](https://www.erdosproblems.com/650).
The original 2N problem was solved by
[van Doorn, Li and Tang](https://arxiv.org/abs/2603.28636).
