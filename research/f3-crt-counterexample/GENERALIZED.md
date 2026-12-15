# Open 3N matching and distinct-gap progression kits

Write K(m) for the minimum size of a finite integer set containing
three-term progressions of m distinct positive common differences.
Then
```
K(m) - 3 ≤ f3(m) ≤ 3 K(m).
```

The two inequalities are logically independent. This is a mathematical
proof; see the Lean audit for which declarations assemble it.

**Upper bound.** Translate an optimal kit so all entries are nonnegative,
take exactly m distinct positive differences d and their starts p(d).
Let L bound d and P bound p(d). Let Q=L!, B=Q(3L+1) and
M=Q(3L+P+2)+1. The labels M+Qd are distinct and pairwise coprime.
Choose X arbitrarily far to the right with each label dividing X+Qp(d).
For N=M+LQ, the open interval (X-B,X-B+3N) contains precisely the first
three terms X+Qp(d)+j(M+Qd), j=0,1,2, from that progression. The preceding
term lies below the start because B+QP<M; the fourth lies above the end
because B>3LQ; the first and third lie strictly inside. For each j the
resulting marks lie in X+jM+QA, giving a total of at most 3|A|.
This construction requires only elementary CRT, not prime progressions.

**A small subadditive bound.** K(m+n)≤K(m)+K(n): dilate a second kit by
a positive integer larger than every first difference. Its positive
differences are now all distinct from the first differences, and taking
the union costs no more than the sum of the sizes.
The eight-point set {0,2,4,5,8,9,10,16} has progressions with each difference
1 through 8, with starts respectively 8,0,2,0,0,4,2,0. For remainders 1,2,3,4
use respectively {0,1,2}, {0,1,2,4}, {0,1,2,4,7}, {0,1,2,4,5,8}.
For 5 and 6 use {0,1,2,4,7,8,14}, and for 7 use the eight-point kit.
These satisfy K(r)≤r+2, and K(0)=0. Division by eight now gives K(m)≤m+2.

**Lower bound.** For any actual label set A of size m and a strict open
window of length 3N, let Gamma(S) be the union of multiple menus of
S⊆A. Each a<N contributes three consecutive multiples strictly inside:
the first is in (x,x+a], so its third is at most x+3a<x+3N.
Only a=N can have just two. For s=|S|≥1, Gamma(S) therefore contains
a kit with at least s−1 distinct positive differences, even when
the endpoints are real rather than integral. Thus
```
K(m) ≤ K(s−1)+K(m−s+1) ≤ |Gamma(S)|+(m−s)+3.
```
The empty set also obeys the resulting inequality by K(m)≤m+2.
Add enough dummy vertices to all menus to obtain a perfect Hall matching;
discarding the dummy choices leaves at least K(m)−3 real matches.
This is the matching step absent from the one-way packing argument.

**Consequence.** Tensoring finite kits with positional bases large
enough to prevent carries in both elements and differences gives
K(ab)≤K(a)K(b). Monotonicity then shows that the log-growth exponent
exists and is inf_{m≥2} log K(m)/log m. The same exponent holds for f3:
K(m) is unbounded (a kit of k points has at most k(k−1)/2 positive
differences), so the constant multiplicative and additive losses vanish
on logarithmic scale. This identifies the exponent with the reciprocal
of the restricted three-projection Katz–Tao exponent over integers:
send (x,x+d,x+2d) to (u,v)=(x+2d,x); the projections u,v,u+v are
controlled by the kit and u−v=2d is injective. Conversely each pair
(u,v) gives the progression (2v,u+v,2u), reversed if needed, with gap
|u−v|. Keep one sign of differences or flip negative pairs; the latter
changes the projection budget by at most a constant. Arbitrary finite
real projection patterns reduce to rational ones by preserving their
linear equalities and avoiding finitely many linear disequalities.

**Provenance.** The progression-to-multiples mechanism and sublinear
prime-union growth predate this work: Green and Ruzsa, *On the arithmetic
Kakeya conjecture of Katz and Tao*, §4, Proposition 4.1, credits earlier work
of Ruzsa and uses Green–Tao in the prime-only direction.
Katz and Tao, arXiv:math/9906097, supply the classical exponent bound.
This is a specialization to the exact matching variant, with an explicit
additive Hall loss; no first-discovery claim is made without more audit.

## Uniform coefficients at the limiting exponent

[Two cuts and a midpoint](TwoCuts.md) gives a written strengthening for
the open length-$3N$ variant. With $\alpha$ the exponent above, it proves
$f_3(m)\ge 2.2067(m-1)^\alpha$ for $m\ge 5$ and a lower limit of
$2.4039$ for $f_3(m)/m^\alpha$. Section 7 compares the new test with
[the formal signed matching test](FiniteMatchingExponent.lean).
Run `python3 check_two_cuts.py` for the exact numerical inequalities.
The entropy and geometric arguments remain written proofs.
