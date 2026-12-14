# Uniform matching in open intervals of length 3N

For every integer m ≥ 9, every m-element subset of [1,N] and every real x ≥ 1,
one can match at least **⌈√(10m−11)⌉** different labels to different multiples
inside (x,x+3N). The formal conclusion is
`Erdos650Three.f3_square_ten : 10*m ≤ (f3 m)^2 + 11` under this size hypothesis.
For example, 100 labels guarantee 32 matches and 1,000 guarantee 100.
The bound improves the elementary leading constant in
[ThreeGap](../THREEGAP.md). The arithmetic-projection approach gives a
larger exponent. The optimal law and priority remain open here.

## Why the constant improves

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
