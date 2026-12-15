# Explicit open-`3N` counterexamples

This package proves, with the repository's unchanged `Erdos650Three.Good`
and `Erdos650Three.f3` definitions,

```lean
Erdos650Three.f3_seventeen_le_sixteen : f3 17 ≤ 16
Erdos650Three.f3_eighteen_le_seventeen : f3 18 ≤ 17
Erdos650Three.f3_nineteen_le_eighteen : f3 19 ≤ 18
Erdos650Three.f3_twenty_le_nineteen : f3 20 ≤ 19
```

These are upper bounds, not claims that the exact values are known. They
disprove perfect matching for all sizes in the open-`3N` variant; they do not
change the original length-`2N` Erdős #650 or any smaller-size lower bound.

## Construction

For each pair `(w,v)` in the small table, put `d = 2w+v`. Let
`Q=63!`, `M=190Q+1`, and `N=M+63Q`. The labels are `M+Qd`.
The codes are distinct. A common prime divisor of two labels would divide
their difference and hence divide `Q`, but every label is 1 modulo `Q`.
The Chinese remainder theorem gives a common positive centre `X>M` with
`X ≡ 2Qw (mod M+Qd)` for every pair.

The only multiples of that label in `(X-M, X-M+3N)` are
`X-2Qw`, `X+M+Qv`, and `X+2M+2Q(w+v)`. The 17-row table has
6 first coordinates, 4 second coordinates and 6 sums, hence at most
16 marks in all. The argument uses integer endpoints within the exact
real-endpoint specification. The replay independently constructs an endpoint,
finds the full menus by quotient bounds, and computes bipartite matching
rank. Rank 16 for this one witness does not give a universal lower bound.

## Prior art and scope

Van Doorn, Li and Tang, [arXiv:2603.28636](https://arxiv.org/abs/2603.28636),
solve the length-`2N` problem and extend their extremal construction to
lengths `cN`, `2≤c<3`. Their published rectangle has distinct third
multiples at length `3N`; it is not this construction. Green and Ruzsa,
[On the arithmetic Kakeya conjecture, §4, Proposition 4.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC6528801/),
already give the broader progression-to-prime-multiple transfer. We make
no novelty claim for sublinearity, the CRT transfer idea, or the original
problem. This package supplies small explicit certificates for the exact
open-window matching spec. The smallest possible deficient size is not
established here.

## Reproduction

```sh
cd research/f3-crt-counterexample
lake exe cache get
lake build
lake env lean -DwarningAsError=true FinalGadgets.lean
python3 replay.py
python3 -O replay.py
```

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
The finite tables use ordinary kernel-checked `decide`.

## General extension

The second layer proves two statements for all sizes, independent of
enumeration beyond finite base fixtures:

- `Erdos650Three.f3_lt_of_ge_seventeen`: every m≥17 fails guaranteed
  full matching, by a dilation of the 17-label instance and a counting
  bound for added labels.
- `Erdos650Three.kit_comparison`: K(m)−3≤f3(m)≤3K(m), with natural
  subtraction on the left. K is the minimum size of a three-term
  progression kit with m distinct positive differences. The upper
  proof lifts arbitrary kits by CRT. The lower proof uses the actual
  real open-window geometry and Hall with dummy marks.

See [the proof](GENERALIZED.md) and [the ten route dispositions](ATTACKS.md).

## A uniform lower bound for the strict open 3N window

[SignedMatching.lean](SignedMatching.lean) proves for every natural m

```lean
Erdos650Three.f3_signed_power (m : ℕ) : (2*m-1)^6 ≤ (f3 m)^11
```

This is a theorem about the 3N variant. The first failure of perfect
matching and the sharp asymptotic exponent remain open here.

[KatzTao.lean](KatzTao.lean) discharges the exact `Lower.SumDifferenceBound`
premise of [LowerDirections.lean](LowerDirections.lean). The estimate and
the injection are due to Katz and Tao, [Theorem 1.1 (4) and §3](https://arxiv.org/abs/math/9906097).
Here is the counting argument used for Lemma 2.1 at length three. At a
point of X write p and r for its fiber sizes under the first and third
maps. The sum of 1/p counts first-map values, and likewise for r. With
w = √(pr), Cauchy–Schwarz first bounds the square of the sum of 1/w by
the product of those two counts. It follows that |X|⁴ is at most that
product times the squared sum of w. Group w by the middle map and apply
Cauchy–Schwarz again. In a middle fiber the squared sum of w is at most
the product of the sums of p and r, precisely the number of paths with
both internal vertices in that fiber. This gives the required constant 1.

For s nonempty labels each below N, use both orientations of the first
three consecutive multiples and one diagonal pair. The resulting 2s+1
differences are distinct, and the two endpoint projections and the sum
projection each have size at most the neighborhood size t. Removing
the possible label N costs at most two orientations. Thus (2s−1)⁶ ≤ t¹¹
for every nonempty subfamily, even when N has only two multiples.

If t < s ≤ m, then (2m−1)t ≤ (2s−1)(t+m−s). Raising to the sixth power
and using the neighborhood estimate gives (2m−1)⁶ ≤ (t+m−s)¹¹.
Hence t+m−s is at least the least integer whose eleventh power is
at least (2m−1)⁶. Hall with dummy choices gives that many actual
matches. The Lean proof also covers m=0 and t≥s.

Run `lake build KitComparison` and `lake env lean -DwarningAsError=true KitComparison.lean`.
The second command prints the axiom reports for the new results.
No priority claim is made.

## Strictness and a numerical certificate

[Finite matching and the real sum–difference constant](PROJECTION_RESULTS.md)
proves a quantitative gap for every finite projection example and every
matching size. No finite cutoff suffices, even with varying window widths.
The same development checks both proposed Formal Conjectures 3b bounds
and a strict 95-decimal lower certificate using a fifteen-point law.
The exact value of the exponent remains open.

## Logarithmic growth

[KitGrowth.lean](KitGrowth.lean) and [KitDigits.lean](KitDigits.lean)
prove the matching exponent exists and give a variational formula.
For the canonical strict open 3N function, the theorem `f3_growth` gives

$$
\lim_{m\to\infty}\frac{\log f_3(m)}{\log m}
=\inf_{n\ge2}\frac{\log K(n)}{\log n}
=\alpha,\qquad \frac6{11}\le\alpha\le\frac{\log 6}{\log 20}<\frac35.
$$

The proof realizes products of kits by positional encoding, with the
radix chosen to recover both gap coordinates. For a fixed n at least 2,
place m between successive powers of n. Monotonicity and the product
inequality bound the growth from above by the n-th ratio up to a term
tending to zero. The kit comparison in [GENERALIZED.md](GENERALIZED.md)
bounds it from below by the infimum up to a term tending to zero.

The signed projection estimate gives the lower endpoint. For the upper
endpoint, take progressions whose entries at each position belong to
the corresponding set below.

| Position | Allowed entries |
| --- | --- |
| First | 0, 2, 6, 14, 18, 20 |
| Middle | 14, 20, 21, 22, 23, 29 |
| Last | 22, 26, 28, 38, 40, 44 |

These sets realize every gap from 1 through 22 except 10 and 13.
Iterating the construction in radix 23 gives 20ᵏ distinct gaps with at
most 6ᵏ values per position. Only the gaps need unique digit expansions.
Carries among the entries do no harm. The resulting theorem is
`K_twenty_power`, and 6⁵ < 20³ gives the strict inequality.

## Optimal three-projection exponent

[ProjectionExponent.lean](ProjectionExponent.lean) identifies the same
limit with the largest real x for which the following holds. Take any
finite set G of integer pairs with at least two distinct differences.
If the first coordinates, second coordinates, and sums each take at
most r distinct values, then

$$
|\{a-b:(a,b)\in G\}|^x\le r.
$$

The Lean definition writes this inequality using logarithms. Repeated
differences are allowed. For one direction, turn each pair into the
progression (2b, a+b, 2a). Translate the starts and gaps separately to
make them nonnegative, then apply the digit construction. For the
converse, send a kit progression (s, s+d, s+2d) to (s+2d, s). Its
difference is 2d and its sum is twice the middle entry. This proves
`projection_iff` and `matching_projection` with constant one.

Run `lake build` and `lake env lean -DwarningAsError=true ProjectionExponent.lean`
to check the final result and print its axiom reports. The convergence
proof formalizes the argument in [GENERALIZED.md](GENERALIZED.md).
The numeric value of the exponent remains open here. No claim of
historical priority or optimality is made for the numeric bounds.

## Exact finite matching criterion

For every real x, [FiniteMatchingExponent.lean](FiniteMatchingExponent.lean)
proves that the following two statements are equivalent.

- Every finite set of integer pairs with d ≥ 2 distinct differences has
  at least one of its first, second or sum projections of size ≥ d^x.
- Every m ≥ 2 satisfies (2m−1)^x ≤ f₃(m).

Thus the limiting exponent itself works at **every** finite size, with
constant one. The Lean statement `projection_iff_signed_matching` uses
logarithmic ratios. The least upper bound on admissible x is attained.
This criterion leaves the numerical value of that exponent open.

The finite transfer starts in [KitExtension.lean](KitExtension.lean).
For n ≥ 1, double the largest gap d of an optimal kit. A progression
starting at p already contains p and p+2d, so adjoining p+4d gives a
new gap at a cost of at most one point. In a Hall subfamily of s ≥ 2
labels, discard the maximum. The remaining s−1 labels have three hits
each, and their neighborhood can be extended to an (m−1)-gap kit for
at most m−s more points. This gives min(m,K(m−1)) ≤ f₃(m).
In particular K(m) ≤ f₃(m)+1 for m ≥ 6 and K(m−1) ≤ f₃(m) for m ≥ 7.

Orient the m−1 gaps both ways and include the diagonal. The result has
2m−1 signed differences. The projection estimate applies to that set.
The full-rank alternative follows from (2m−1)³ ≤ m⁵ for m ≥ 2 and the
previous exponent bound below 3/5. Conversely, taking the growth limit
in the finite matching criterion recovers the projection estimate.

Run `lake build FiniteMatchingExponent`, then
`lake env lean -DwarningAsError=true FiniteMatchingExponent.lean`.

## Strict open windows of varying width

Let w(m) be an arbitrary real multiplier with 3 ≤ w(m) < 4 for every m.
Write R(m) for the guaranteed rank in a strict open window of length w(m)N.
The function w can approach 4 at any rate. For m ≥ 6,

    f₃(m) ≤ R(m) ≤ 3 f₃(m) + 3.

Consequently log R(m) / log m has the same limit as at width three. For
every real exponent x, the projection inequality is equivalent to the
finite tests (2m−1)^x ≤ R(m) for all m ≥ 2. The Lean statement uses logs.
This result does not include the endpoint w(m) = 4.

[WidthThree.lean](WidthThree.lean) places a kit in the window. With Q the
factorial stride, L a bound on all gaps and P a bound on all starts, take
M = QC+1 so large that (4−w(m))M > QP + 4LQ. Choose X > M by CRT with
M+Qd dividing X−QP+Qp(d) for every gap d. In the open window starting at
X−M with N=M+LQ, the preceding multiple lies at or below the left endpoint.
The multiple three steps after the prescribed one is at least X−QP+3M,
strictly above the right endpoint. Thus the same three copies of a kit
cover every hit, independently of how close w(m) is to four.

[WidthExponent.lean](WidthExponent.lean) combines that upper bound with
interval containment and the one-point extension theorem. Run
`lake build WidthExponent` to check both modules.
