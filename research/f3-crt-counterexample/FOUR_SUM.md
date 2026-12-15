# Four sums improve the exact nineteen-point ratio

Write H for source entropy, M for the maximum of the three projection
entropies (X, Y and X+Y), and R = H/M. For injective differences H = H(X−Y).
Let R₁₉ be the ratio of the actual rational law in [#100](https://github.com/Svyable/erdos-650/pull/100).
[FourSumTransfer.lean](FourSumTransfer.lean) proves

    path19 < R₁₉ < R₁₉ + 5·10⁻⁴⁰⁰⁴ < R₃₆₃ ≤ C₃b.

The increment is a guaranteed lower bound. The previous 295 digits alone
cannot distinguish these ratios. The proof compares the entropies symbolically.
See [NINETEEN.md](NINETEEN.md) and PathComparison.lean for the comparison
to the Mosaic Intelligence witness on [Tao's tracker](https://teorth.github.io/optimizationproblems/constants/3b.html).
No claim of priority or global optimality is made.

## Why the extra atoms help

Take two independent copies of the old law and combine their coordinates
in radix 32. Add (38,28) and (28,38) with mass t = 10⁻⁴⁰⁰⁰ each, then
divide all weights by W = 1+2t. The grid has differences i+32j for
−9 ≤ i,j ≤ 9. The two new differences ±10 are unused. The four sums
are 33, 34, 65 and 66. Both additions land on sum 66. On each coordinate
one addition reuses 28 and the other creates 38.

Thus the source gains two terms of order −t log t while every projection
pays at most one such term. For a reused bin with mass at least exp(−K),
the unnormalized entropy increase is at most Kt. [Splice.gain](Splice.lean)
works for an arbitrary positive finite law with these reuse conditions.
For K ≥ 0, 0 < t ≤ 1, −log t ≥ 11K+72 and 0 ≤ c ≤ 11/6 it gives

    W(H′ − cM′) ≥ 2(H − cM) + t.

[FourSum.improve](FourSum.lean) uses K = 331 log 10. Set c = R₁₉,
using Katz–Tao for the ceiling. Since W ≤ 3 and M′ ≤ 363, the gain
exceeds t/2000. This is an improvement over a specified finite law.
It gives no separation from the supremum over all two-sum paths.

[SupportCheck.lean](SupportCheck.lean) checks the two coordinate
support counts. Each equals the prime 101. In a separated product both
counts would factor, so each coordinate would live in just one factor.
Different factors would require at least 101² atoms. The same factor would
leave the other with just one distinct pair.

With q = R₁₉ + t/2000, FourSum.transfer proves α < 1/q, failure of the
constant-one signed matching test of [#87](https://github.com/Svyable/erdos-650/pull/87),
and eventual strict failure uniformly in widths [3,4).

## Where the upper search stops

[Seven.exact_cut](SevenBarrier.lean) determines the optimum of the real
linear constraints written out in Seven.Feasible. They encode the 30
Shannon rows, three conditional independence equations, normalization
and projection caps, and both selected Matúš tuples of Lluis Eriksson's
[Q7A certificate](https://github.com/lluiseriksson/c3b-katz-tao-world-record/blob/5ac7cf200774f73eb1b28bcb3aa6d605844ab1eb/cert_c3b_1002539_550576.json).
All natural parameters are allowed in both families. Eriksson's dual uses
3 and 47. A matching feasible vector has objective 12030468 at scale
6606912. Hence the exact optimum is 1002539/550576. Any improvement in
this framework must exclude that vector. Feasibility does not imply
entropic realizability. The theorem neither verifies the semantic reduction
to these rows nor improves the provisional upper bound.

Separately, scan_seven.py checks the vector by integer arithmetic on the
67 listed flats, including 487 monotonicity and 2462 submodularity tests.
For negative Ingleton configurations it checks 7120 parameter families
in total, including conditioned tests, where the required intermediate
joins are available. Each quadratic is minimized over positive integers.
This wider scan is computational and does not enter the Lean proof.

## Replay and credits

From this directory, with the linked certificate downloaded unchanged, run

    python3 generate_nineteen.py
    lake build FourSumTransfer SevenBarrier PathComparison
    python3 scan_seven.py cert_c3b_1002539_550576.json

The scan checks the SHA-256 digest. The Lean build needs no certificate file.
The entropy argument builds on Ruzsa, Lemm and Green–Ruzsa. See
[ENTROPY_PATH.md](ENTROPY_PATH.md) and [NINETEEN.md](NINETEEN.md) for
Mosaic Intelligence, Carlos Toledo, Y. Lin, Formal Conjectures #9087 and
the earlier Svyable work (#87, #95–#98, #100), including the entropy gap
estimates adapted here. The upper search uses Eriksson's data and dual,
the coupling work of Rahim Iqbal and inequalities of Matúš and Csirmaz.
Developed with OpenAI Codex.
