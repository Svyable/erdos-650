# The open 3N matching exponent and the real sum-difference constant

For every positive real c, the following statements are equivalent.

* For all finite real sets A, B and all G contained in A × B, the number of distinct differences on G is at most the c-th power of the largest of |A|, |B| and the number of distinct sums on G.
* For every integer m ≥ 2, the number of guaranteed distinct matches in the strict open 3N problem is at least (2m−1)^(1/c).

See `KakeyaMatching.lean`, theorem `kakeya_iff_matching`. In particular, if α denotes the limit of log f₃(m) / log m, then the least admissible positive real c is 1/α. The endpoint inequality holds simultaneously for every m ≥ 2. The exact value of the constant and the first failure of full matching remain open in this work.

## Proof

In any rational vector space, take the finite set consisting of both coordinates of each edge and their sums and differences. A rational linear functional separates the set. To see this, avoid zero on its nonzero pairwise differences by induction. At each step perturb by a coordinate functional nonzero on the new difference. Only finitely many rational perturbation parameters are forbidden. Clear denominators on the finite set. This preserves all four cardinalities exactly. Conversely, multiples of one nonzero vector realize any integer profile. This proves `profile_universality` in every dimension.

The ambient sets can be restricted to the two coordinate images for the tightest test. The empty and singleton difference cases are automatic. Apply the integer equivalence from #87 and use monotonicity of the logarithm. The limit statement uses #86.

## Scope and provenance

The [real normalization](https://github.com/teorth/optimizationproblems/blob/main/constants/3b.md) is the standard Kakeya-type constant C3b. Finite additive modeling is classical. See also [Katz and Tao](https://arxiv.org/abs/math/9906097) on arithmetic projections and [Green and Ruzsa](https://doi.org/10.1007/s10998-018-0270-z) on arithmetic Kakeya equivalences. This contribution connects the exact real formulation and all finite matching inequalities to the repository's integer results. No new numerical record or historical priority is asserted.
