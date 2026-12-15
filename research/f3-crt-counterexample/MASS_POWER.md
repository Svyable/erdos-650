# One distribution suffices for the arithmetic Kakeya exponent

**Status.** The equivalence is unconditional. The proposed square inequality
remains open. This work does not improve either numerical endpoint of the
[3b tracker](https://teorth.github.io/optimizationproblems/constants/3b.html).

## Criterion

Let $E$ be a finite nonempty list of integer pairs with distinct signed
differences. Take a probability distribution $p$ positive on the endpoints.
For $b>0$, $0\le t\le1$ put
$a=t/(2b)$, $q=(1-t)/b<1$, $r=1/(1-q)$ and define

$$
B_z=\sum_{(x,y)\in E,\ x+y=z}(p_xp_y)^a,
\qquad Z=\sum_{z\in X+_E Y} B_z^r .
$$

The Lean definition allows a budget of at most one on every finite subset
of integers, with positivity required only on the endpoints. Restriction
to the endpoints and normalization can only increase the energy.

For $0<c\le1002539/550576$, [PowerEnergy.lean](PowerEnergy.lean)
proves in `Power.record_iff` that $C_{3b}\le c$ iff there exists
$0.6325984<t<0.8520412$ such that $Z$ is uniformly bounded for $b=1/c$.
The same $t$ and constant must work for every list and every distribution.
Every such finite bound implies $Z\le1$ at that weight. Thus a single
example above one forces arbitrarily large examples for that weight.
It takes more to refute the exponent, since another weight might succeed.
At the exact matching exponent, `Power.optimal` proves the sharp inequality
for some $0.61488<t<0.86634$.

## Why the losses disappear

1. [Diagonal.lean](Diagonal.lean) replaces two endpoint marginals by their
   average. Each atom retains at least half its original mass. The logarithmic
   loss in the entropy inequality is at most $t\log 2+b\log K$ if the
   diagonal partition sum is bounded by $K$. Apply this to encoded independent
   copies of the original law and average the two marginals **after** forming
   the product. The entropy deficit scales with the number of copies while
   the loss stays fixed. This recovers the full [partition inequality](KAKEYA_DUAL.md).
2. Group the diagonal sum by $z$. Its value is $\sum_z B_z s_z^q$.
   The choice $s_z=B_z^r/Z$ gives $Z^{1-q}$. Conversely the weighted
   arithmetic–geometric mean inequality bounds each term by
   $(1-q)B_z^r+qs_z$. Hence a uniform energy bound suffices for the
   diagonal argument. The normalization and converse both use only
   positive atoms on occupied bins.
3. Apply the previously proved equivalence with real projections and
   finite matching. [SquareTransfer.lean](SquareTransfer.lean) includes
   the one-label case separately via the kit lower bound.

## A concrete sufficient inequality

Set $b=50/91$ and $t=66/91$. Then $r=2$ and $a=33/50$.
The only hypothesis of `Power.square_transfer` is a universal finite bound on

$$
\sum_z\left(\sum_{(x,y)\in E,\ x+y=z}(p_xp_y)^{33/50}\right)^2.
$$

It would imply $C_{3b}\le91/50$ and
$\operatorname{widthRank}(w,m)\ge(2m-1)^{50/91}$ for every $m\ge1$
and every $w\ge3$, including $f_3$ at $w=3$. The strict numerical
comparison is checked in Lean. This specific weight is a sufficient target.
The equivalence above allows other weights.

Run `python3 search_square.py` with NumPy for a floating-point falsification
attempt. It makes 100 starts at each of 14 sizes, selecting one pair per
nonnegative gap, reflecting for the opposite gap, then alternating pair
selection with updates to the distribution. It uses intervals of at most 40
points and may miss other configurations and local maxima. No candidate
passed the numerical trigger $1+10^{-9}$ in this run. This is no certificate.

## Priority and verification

[Green–Ruzsa, §2](https://arxiv.org/pdf/1712.02108) covers entropy and
tensorization in arithmetic Kakeya. [Carlen–Cordero-Erausquin](https://webusers.imj-prg.fr/~dario.cordero/Docs/articles/subadd.pdf)
gives general entropy and Brascamp–Lieb duality. The
[tracker](https://teorth.github.io/optimizationproblems/constants/3b.html)
credits weighted inequalities to Farnamfar, Iqbal and Eriksson.
The sum optimization is ordinary Hölder duality. The specialization here
combines the diagonal reduction, uniform loss removal and optimal-weight
criterion with finite matching. Historical priority for that combination
is unestablished. This argument does not assume the reported record.

Run `lake build SquareTransfer` and check the axiom reports with
`lake env lean -DwarningAsError=true` on each new Lean file.
