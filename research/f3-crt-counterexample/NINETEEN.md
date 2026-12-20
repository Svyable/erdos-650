# Arithmetic Kakeya with nineteen differences

## Benchmarks

[Tao's C₃b entry at 13dfdb3](https://github.com/teorth/optimizationproblems/blob/13dfdb3d5e41a6bed93a5b9e4d79acd103a08c03/constants/3b.md)
records Mosaic Intelligence's 13-point witness, independently replayed by Carlos Toledo.
Its full rational law is the comparison target, including digits beyond 1.77898884.
The strongest independently replayed upper certificate there is Atrin Farnamfar's
209357544569848128/114631769327023765 (Arhan Canli's replay).
Rahim Iqbal's 122/67 and L. Eriksson's 1002539/550576 are stronger provisional
bounds, in that order. No numerical improvement on Eriksson is claimed.

## Lower endpoint

For −9 ≤ i ≤ 9 take x = 1 + ⌊i/2⌋ and y = 1 + ⌊−i/2⌋.
Then x−y = i and x+y is 1 or 2. The ten integers in
[generate_nineteen.py](generate_nineteen.py) divided by 10³³⁰ are masses
per signed atom, indexed by |i|. They sum to one with nonzero indices counted twice.

Write H for Shannon entropy and R = H(X−Y)/max(H(X),H(Y),H(X+Y)).
Let q be the explicit fraction with denominator 10²⁹⁵ in
[NineteenTransfer.lean](NineteenTransfer.lean). The independent interval calculation
gives q < R < q + 10⁻²⁹⁵ and the following strict bounds on R minus each old ratio.

| Law | Lower gain | Upper gain |
| --- | ---: | ---: |
| [Mosaic, PR 92](https://github.com/teorth/optimizationproblems/pull/92) | 4.069 × 10⁻³⁵ | 4.070 × 10⁻³⁵ |
| [17 atoms, PR 97](https://github.com/Svyable/erdos-650/pull/97) | 1.863 × 10⁻²⁰⁹ | 1.864 × 10⁻²⁰⁹ |
| 17 atoms recomputed at denominator 10³³⁰ | 9.606 × 10⁻²⁷⁹ | 9.607 × 10⁻²⁷⁹ |

The first gain largely reflects reoptimizing Mosaic's weights, as Y. Lin already
observed in [PR 185](https://github.com/teorth/optimizationproblems/pull/185).
The last row controls for precision. None of these comparisons asserts a
global optimum on any support or historical priority.

To find weights we followed the stationary equations from PR 97. Solve
log pᵢ = a(log P_X(xᵢ) + log P_Y(yᵢ)) + b log P_S(xᵢ+yᵢ),
normalization and H(X) = H(S) with S = X+Y in log coordinates.
Starting at the 17-point law with log p₉ = −650 gives a ≈ 0.669996062,
b ≈ 0.438996717. Round all outer masses to the grid and set the central
mass by normalization. The search is unnecessary for verification.

Lean checks the new witness directly using 1024-bit dyadic log bounds,
injectivity, the finite-alphabet entropy theorem and the exact identity
C₃b = 1/α. Here α is the limiting open-3N matching exponent.
It proves C₃b > q, α < 1/q, failure of the constant-one signed test at
1/q by [PR 87](https://github.com/Svyable/erdos-650/pull/87), and failure
at every sufficiently large size simultaneously for all widths in [3,4).
[PathComparison.lean](PathComparison.lean) proves that the actual Mosaic and
PR 97 laws satisfy H(X−Y) < q max(H(X),H(Y),H(X+Y)).
The finer gain intervals and same-precision control use separate Python proofs by rational
outward intervals, using 370 atanh terms with scale 2¹¹⁵². They check that
each old upper enclosure is below q. Both checks were prepared in this session.

## Universal finite inequality

Let d ≥ 2 count distinct differences and let r bound the three projections
of any finite set of pairs in a torsion-free abelian group. Repeated differences
are allowed. [BalancedGap.lean](BalancedGap.lean) proves

    log r − α log d ≥ log 2 / (11 (2r⁶ − 1)).

For r < d this improves the previous denominator 11(4d⁶ − 1).
If r ≥ d one may retain the stronger elementary slack. This term tends to
zero with r and leaves the asymptotic upper endpoint open.

Indeed set k = 2r⁵ and n = rk−1. The one-defect construction from PR 95
has (n+1)dⁿ differences and projection budgets rⁿ⁺¹, (n+1)rⁿ, rⁿ⁺¹.
Tensor with the horizontal segment of length k, whose budgets are k, 1, k.
The three budgets now agree at krⁿ⁺¹ and the difference count is k²rdⁿ.
Applying the sharp projection inequality and taking logs gives

    n(log r − α log d) ≥ (2α−1)log 2 + (11α−6)log r ≥ (log 2)/11.

The last step uses Katz–Tao's α ≥ 6/11. For r ≥ d the result follows
directly from α < 3/5. [MatchingBudget.lean](MatchingBudget.lean)
transfers the same inequality to d = 2m−1 and r = f₃(m) for every m ≥ 2.

## Reproduce

From this directory run

    python3 generate_nineteen.py
    python3 compare_nineteen.py
    python3 generate_comparison.py
    lake build NineteenTransfer MatchingBudget PathComparison

Based on [PR 95](https://github.com/Svyable/erdos-650/pull/95),
the generator and numerical method in PR 97, and the width transfer from
[PR 96](https://github.com/Svyable/erdos-650/pull/96).
The horizontal segment technique also appears in [PR 99](https://github.com/Svyable/erdos-650/pull/99)
for unequal projection sizes. Here it balances a one-defect product.
See [ENTROPY_PATH.md](ENTROPY_PATH.md) for the Ruzsa, Lemm and Green–Ruzsa
entropy argument and earlier support history. The formal statement in
Constant3b.lean derives from Formal Conjectures PR 9087. Developed with OpenAI Codex.
