# Two cuts and a midpoint for the open $3N$ matching problem

**Written proof · December 14, 2026.**
This note concerns the length-$3N$ variant in [Svyable/erdos-650](https://github.com/Svyable/erdos-650). It does not settle the first deficient size or change the known solution of the original length-$2N$ problem. [FiveTerms.lean](FiveTerms.lean) formalizes §4 with a finite improvement. [HallError.lean](HallError.lean) verifies the algebraic transfer in §5. The entropy input and the full matching deductions remain written proofs. No priority claim is made.

## Result

The main result in §6 strengthens the lower bound at the exact growth exponent. For the optimal three-projection sum–difference exponent $C$, it gives a uniform coefficient of **2.2067** with the perfect-matching cap and a limiting lower coefficient of **2.4039**. Section 5 strengthens the finite error term in the second bound below.

Let $f_3(m)$ be the least possible maximum matching size from $m$ distinct labels in $\{1,\ldots,N\}$ to their positive integer multiples in the open interval $(x,x+3N)$, over all admissible $N$ and real $x\ge 1$. Put
$$
p=\frac{209357544569848128}{114631769327023765},
\qquad 1/p=0.5475406657\ldots.
$$
Using [Farnamfar, Theorem 1](https://arxiv.org/pdf/2611.19594#page=2) as an external mathematical input, for every $m\ge1$ we have
$$
\boxed{ f_3(m)\ge \min\{m,\ 2.37(m-1)^{1/p}\}. }
$$
Further, writing $n=f_3(m)$, either $n=m$ or
$$
\boxed{m-1\le (n/2.6238)^p + \frac{n^3}{1+3\sqrt3\,n^{5/4}}. }
$$
In particular $\liminf_{m\to\infty} f_3(m)/m^{1/p}\ge 2.6238$. This error is strictly smaller than the preliminary $n^{7/4}/(3\sqrt3)$ obtained in §4. Its presence prevents the deduction of a uniform coefficient of 2.6238 from this bound alone.

With just the classical Katz–Tao argument, the same two statements hold with $(p,2.37,2.6238)$ replaced by $(11/6,2.34,2.6079)$. The baseline [PR 86](https://github.com/Svyable/erdos-650/pull/86) gives $(2m-1)^6\le f_3(m)^{11}$, corresponding to the limiting coefficient $2^{6/11}=1.45948\ldots$ at exponent $6/11$. The geometric gain here comes from a choice of signed triples for which the midpoint predicts the orientation. The exponent improvement uses the cited external theorem.

## 1. Projection input

Write $H$ for entropy in bits. For finitely supported integer-valued $X,Y$, use
$$
H(X-Y)\le aH(X)+bH(Y)+cH(X+Y),\qquad p=a+b+c.
\tag{1}
$$
The weights in Farnamfar's preprint are
$$
 (a,b,c)=\frac{(80908638342740092,74518340847137328,53930565379970708)}{114631769327023765}.
$$
The argument works with any positive weights satisfying (1) and $p>7/4$. We have not independently replayed that preprint's certificates.

For the classical alternative, the weights $(2/3,2/3,1/2)$ follow from [Katz–Tao, §3](https://arxiv.org/pdf/math/9906097#page=4) by retaining the three sizes. In detail, select one pair for each difference and let $g$ be the number of pairs. Let $A,B,C$ be the numbers of first coordinates, second coordinates and sums. The set $V$ in their equation (12) has size at least $g^2/A$. The three projections used in their path estimate (14) have sizes at most $C^2,B^2,CB$, respectively. Thus their number of paths is at least $|V|^4/(C^3 B^3)$. Their injection into the product of $V$ and the two coordinate sets gives at most $|V|AB$ paths. Hence $g^6\le A^4B^4C^3$.

To pass to (1), first use a rational joint law and the set of all pairs of strings with exactly this joint type, choosing lengths divisible by a common denominator. Each projected set is the whole of the corresponding marginal type class by permutation symmetry. The same proof applies in the abelian group of integer strings. Taking logarithms and dividing by length gives (1) by the multinomial formula and Stirling's estimate. Continuity covers all laws on a fixed finite support.

## 2. Which triple to use

For a subset $S$ of the labels, let $T$ be its union of multiples inside the window, $t=|T|$, and
$$
 M=T\cap(x+N,x+2N],\qquad O=T\setminus M,\qquad z=|M|/t.
$$
Write $L,R$ for the two parts of $O$ and split $M$ at $x+3N/2$, including equality on the left. Remove label $N$ if present. Choose a nonempty family of $g$ remaining labels, and let $q$ be the fraction having at least two multiples in $M$. In this situation $0<z<1$.

Choose a label $d$ uniformly and a fair independent sign $J$. For the plus sign take its first middle multiple $Z$ and put $(X,Y)=(Z-d,Z+d)$. For the minus sign take its last middle multiple $Z$ and put $(X,Y)=(Z+d,Z-d)$. There is a middle multiple since $d<N$. Both neighbors of any middle multiple lie strictly inside the full window, also for real endpoints. Thus $X$ always belongs to the designated outer side, $Y\in T$, and $X+Y=2Z$. Given either sign, $X-Y$ takes $g$ distinct values uniformly. Apply (1) for each sign and average.

There are three entropy bounds. Below $h$ denotes binary entropy, extended continuously at 0 and 1.

* $H(X\mid J)\le \log_2(t(1-z)/2)$, by averaging the two outer log sizes.
* Define $\delta=1$ for the whole family. We may instead take $\delta=0$ whenever every chosen label has at most two middle multiples. Then
  $$
  H(Y\mid J)\le h(q)+(1-q)\log_2(t(1-z)/2)+q\log_2(tz/2)+\delta q.
  $$
  Indeed, disclose whether the label has multiple middle hits. With one hit, $Y$ is on the opposite outer side. With several hits, $Y\in M$, costing at most $\log_2(tz)$. With exactly two hits, one is in each half of $M$. The sign specifies the half containing $Y$, saving one bit on average. Terms with zero probability contribute zero.
* For a label with several middle hits, its first hit is in the left half and its last hit is in the right half. For $d\le N/2$ this follows because each half has length $N/2$. For $d>N/2$, no half can contain two hits. Guess $J$ from the half containing $Z$. This succeeds for all labels with several hits and half of the time for labels with one hit. The error indicator plus $Z$ determines $J$, so $H(J\mid Z)\le h((1-q)/2)$. Consequently
  $$
  H(Z\mid J)\le\log_2(tz)-1+h((1-q)/2).
  $$

## 3. Eliminating the profile

Inserting these bounds in (1) and maximizing over $z$ gives
$$
\log_2(g/t^p)\le F_\delta(q)
=-a-b+\delta bq+b h(q)-c+c h((1-q)/2)
-p h\left(\frac{c+bq}{p}\right).
\tag{2}
$$
Indeed the coefficients of $\log_2 z$ and $\log_2(1-z)$ are $c+bq$ and $a+b(1-q)$, giving the maximizing $z=(c+bq)/p$.

This is a concave function. For $w=(c+bq)/p$, the variance decomposition of a Bernoulli law of mean $w$ as a mixture with means $0,q,1$ and weights $a/p,b/p,c/p$ gives
$p w(1-w)\ge b q(1-q)$.
Using $h''(u)=-1/(u(1-u)\ln 2)$, the second derivative of $b h(q)-p h(w)$ is therefore nonpositive. The remaining entropy term is concave as well.

Thus a tangent upper bound tested at both endpoints suffices. In the following table, for $e=0,1$, the values satisfy
$$
 F_\delta(q_0)+(e-q_0)F'_\delta(q_0)+p\log_2 K<0.
$$
All displayed finite decimals in the table are exact rationals.

| Input | $\delta$ | $q_0$ | $K$ |
|---|---:|---:|---:|
| Farnamfar | 1 | 0.510335 | 2.37 |
| Farnamfar | 0 | 0.316903 | 2.6238 |
| Katz–Tao | 1 | 0.527772 | 2.34 |
| Katz–Tao | 0 | 0.333969 | 2.6079 |

The accompanying `check_two_cuts.py` verifies these eight signs and the eight additional signs in §6 using exact fractions. For $y=(x-1)/(x+1)$, it truncates $\ln x=2\sum_{j\ge0} y^{2j+1}/(2j+1)$ after 54 terms with absolute remainder at most $2|y|^{109}/(109(1-y^2))$. The verified conclusion is $g\le(t/K)^p$. No numerical optimizer is required.

## 4. Many middle hits force a five-term progression

Let $r$ count labels below $N$ having at least three middle multiples. For each, form two signed five-term progressions. Start one at the predecessor of the first middle multiple and run forward. Start the other at the successor of the last middle multiple and run backward. Their signed steps are distinct, and their successive positions are in $O,M,M,M,T$. Write $o=|O|$ and $k=|M|$.

Here is a direct projection count. Assume $r>0$. Form the set $V$ of ordered pairs of these progressions sharing their initial point, denoted by $(u,d,e)$ with initial point $u$ and signed steps $d,e$. By Cauchy–Schwarz, $|V|\ge(2r)^2/o$. Form ordered pairs $(u,d,e),(v,D,E)$ in $V$ with
$$
 u+d=v+D,\qquad u+e=v+E.
$$
There are at least $|V|^2/k^2$ such pairs. Encode one by
$$
 P=u+2d,\qquad Q=u+3e,\qquad R=v+4D.
$$
These lie in $M,M,T$. Crucially, $3E=Q-2P+R$. Hence $E$ is known, and its unique progression gives $v$. Now recover $D$ from $R$, then $u=2(v+D)-P$, then $d,e$ from the shared positions. This proves injectivity, giving
$$
 (2r)^4\le o^2 k^4 t,\qquad
 r\le \tfrac12 z\sqrt{1-z}\,t^{7/4}\le t^{7/4}/(3\sqrt3).
$$
The last inequality uses the maximum at $z=2/3$. The argument uses five actual progression terms. It does not identify four consecutive terms with the different projection system of Katz–Tao §4.

### A finite improvement from missing triples

The [Lean development](FiveTerms.lean) proves a stronger inequality for every finite set $T$ containing the open-window multiples of the selected labels. In particular, $T$ may include the multiples of other labels. The label set consists of $r$ distinct positive integers $d<N$ with at least three hits in the half-open middle interval. The start $x$ and scale $N$ may be real.

The identity $Q+R-2P=3E$ prevents the code from representing any triple with $Q+R=2P$, since $E$ is a nonzero signed step. This excludes all $k$ diagonal triples. For each of the $2r$ signed progressions with start $u$ and step $d$, it also excludes

$$
 (P,P-d,P+d)\qquad\text{for }P=u+2d,\ u+3d.
$$

All these triples belong to $M\times M\times T$. They are off the diagonal, the difference of their first two entries recovers the signed step, and the two centers are distinct. There are at least $k+4r$ missing triples. Keeping this loss through the two counting inequalities gives

$$
 (2r)^4+o^2k^2(k+4r)\le o^2k^4t.
$$

Since $4t^3-27ok^2=(k-2o)^2(4k+o)$, one has $729o^2k^4\le16t^6$. For $r>0$, multiply the preceding count by $k^2$ and move the loss to the right. We obtain $16r^4k^2\le o^2k^4(k^2t-k-4r)$, with nonnegative last factor. Substitute the product bound, use $k\le t$ and cancel. This yields

$$
 \boxed{729r^4+t^4(k+4r)\le t^7.}
$$

For $r=0$, this follows from $k\le t$ and integrality. This result is strict relative to the earlier $729r^4\le t^7$ whenever $k>0$. It improves the finite error term without changing the leading asymptotic coefficient.

The declarations `five_terms_target`, `five_terms_defect`, `middle_hits_defect` and `middle_hits_bound` separate the projection argument, the excluded triples, the real-window construction and the final estimate. The target version also allows the restriction $Q+R-2P\in3D$, where $D$ is the set of signed steps.

Run the following from this directory with the pinned toolchain.

```sh
lake build FiveTerms HallError
lake env leanchecker -v FiveTerms
lake env leanchecker -v HallError
python3 check_two_cuts.py
```

## 5. Passing to matchings

Let $s=|S|$. Using the $\delta=1$ row on all labels below $N$ gives $s-1\le(t/K_1)^p$. Using the $\delta=0$ row after excluding the $r$ labels from §4 gives $s-1\le(t/K_0)^p+t^{7/4}/(3\sqrt3)$. Empty families satisfy the relevant estimate trivially.

By the defect form of Hall's theorem, the maximum matching size in the given instance is $n=t+m-s$ for a minimizing $S$. If $n<m$, then $s>t>0$. For either right side $B$ above, the ratio $B(u)/u$ is increasing for $u>0$. Hence
$$
 B(n)\ge (n/t)B(t)\ge (n/t)(s-1)\ge s-1+(n-t)=m-1.
$$
Taking the least matching size gives both claims. Since $p>7/4$, the second term in the second estimate is lower order as $n\to\infty$, which the first estimate guarantees as $m\to\infty$.

### Keeping a finite correction at the matching rank

The count in §4 improves the implicit bound at every deficient rank. Take either row with $\delta=0$, or the intrinsic version in §6, with the corresponding exponent $p$ and coefficient $K_0$. Set

$$
 E=\max\{0,m-1-(n/K_0)^p\}.
$$

Then $n<m$ implies

$$
 \boxed{729E^4+4n^4E\le n^7.}
$$

In fact the left side can be increased by $n^4k$, where $k$ counts middle points in the neighborhood of the minimizing Hall set. To see this, put $a=(t/K_0)^p$ and $b=(n/K_0)^p$. The preceding estimates give $s-1\le a+r$ and $an\le bt$. Also $(m-1)t\le(s-1)n$, so $Et\le rn$. Write $\lambda=n/t\ge1$. Then

$$
\begin{aligned}
729E^4+n^4(k+4E)
&\le\lambda^5\big(729r^4+t^4(k+4r)\big)\\
&\le \lambda^5 t^7\le n^7.
\end{aligned}
$$

The lemma `hall_error` in [HallError.lean](HallError.lean) verifies this transfer from the numerical Hall and comparison hypotheses, including the case $E=0$. The estimate for labels with at most two middle hits still uses the written entropy argument. The correction strengthens the finite error bound while preserving the exponent and leading coefficient.

**An explicit finite error.** Let $A=n^{7/4}/(3\sqrt3)$, so that $729A^4=n^7$. The tangent inequality $E^4\ge4A^3E-3A^4$ gives $(729A^3+n^4)E\le n^7$. Consequently

$$
\boxed{m-1\le (n/K_0)^p+\frac{n^3}{1+3\sqrt3\, n^{5/4}}.}
$$

The earlier error term $A$ decreases by exactly $\sqrt n/(27+3\sqrt3\, n^{-5/4})$ in this explicit version. At $n=10^6$ the decrease is about $37.04$. These comparisons concern the real-valued upper bound on the error. They do not imply that an extremal example realizes it. The lemma `error_tangent` proves the polynomial inequality used in this simplification.

## 6. A bound at the exact growth exponent

Let $C$ be the least real exponent for which every finite nonempty set of integer pairs has at most $B^C$ distinct differences when the numbers of first coordinates, second coordinates and sums are all at most $B$. Thus $C$ is a supremum of log ratios for $B>1$, and the inequality holds at $C$ itself. The classical bound and [Lemm, Theorem 2.1](https://arxiv.org/pdf/1404.3745#page=3) give $7/4<C\le11/6$. Finite sets of vectors over the integers can be encoded into integers by sufficiently separated digits preserving all involved sums, differences and equalities. More generally, any finite subset in a torsion-free abelian group lives in a finitely generated free abelian subgroup.

**Intrinsic bound.** Independently of the precise value of $C$, for $m\ge1$ we have
$$
 \boxed{f_3(m)\ge\min\{m,2.2067(m-1)^{1/C}\},\quad
 \liminf_{m\to\infty}f_3(m)/m^{1/C}\ge 2.4039.}
$$
This version does not rely on the newer preprint. We do not know whether the liminf is finite or whether this lower bound is sharp.

**Finding admissible weights.** The type argument of §1 gives
$$
 H(X-Y)\le C\max\{H(X),H(Y),H(X+Y)\}
$$
for all finitely supported integer pairs. For each law form a vector in $\mathbb R^3$ by subtracting $H(X-Y)$ from each entry of $C(H(X),H(Y),H(X+Y))$. The cone generated by these vectors misses the open strictly negative orthant. Indeed any element in that orthant could be approximated by a rational nonnegative combination still in it. Clear denominators, take independent products in the resulting multiplicities and encode them using separated digits. Entropies add, contradicting the displayed maximum inequality.

Finite-dimensional separation from the open orthant gives a nonzero linear functional nonnegative on the cone and nonpositive on the negative orthant. Its coefficients are nonnegative. Normalize them to sum to one, multiply by $C$, then average with the inequality for $(Y,X)$. This proves (1) with weights $(u,u,C-2u)$. Taking $Y=-X$ with $X$ nonconstant gives $2u\ge1$, and taking $Y=0$ gives $C-u\ge1$. Consequently
$$
 3/11\le 1/(2C)\le u/C\le 1-1/C\le5/11.
$$

**Uniform constants.** Before maximizing over $z$ in §3, the bound on $\log_2(g/t^C)/C$ is affine in $u/C$. It suffices to bound the right side at the two endpoints. Equivalently use the numeric expression in (2) with normalized weights $(v,v,1-2v)$ and total 1. These endpoint weights only evaluate a bound and need not themselves satisfy (1). The tangent tests in the companion script use

| $v$ | $\delta$ | $q_0$ | $K$ |
|---|---:|---:|---:|
| $3/11$ | 1 | 0.528288 | 2.2067 |
| $5/11$ | 1 | 0.415683 | 2.2067 |
| $3/11$ | 0 | 0.391154 | 2.4039 |
| $5/11$ | 0 | 0.158742 | 2.4039 |

It follows that $g\le(t/K)^C$, and §§4–5 give the stated result, including $m-1\le (n/2.4039)^C+n^3/(1+3\sqrt3\,n^{5/4})$ for $n=f_3(m)<m$.

**Why the exponent is exact.** The existing [kit comparison](https://github.com/Svyable/erdos-650/blob/main/research/f3-crt-counterexample/GENERALIZED.md) proves the upper transfer $f_3(m)\le 3K(m)$ for the minimum size $K(m)$ of an integer set supporting $m$ distinct positive three-term progression gaps. For any finite donor with $D>1$ differences and projection sizes at most $B$, take its $j$-fold product and encode it into integer pairs. The triples $(2X,X+Y,2Y)$ have signed gaps $Y-X$. Adding a common sufficiently large trend $(0,L,2L)$ makes all gaps positive and preserves distinctness. Their union costs at most $3B^j$ points. Taking $j=\lceil\log_D m\rceil$ gives $f_3(m)\le9B\,m^{\log B/\log D}$. Let $\log D/\log B$ approach $C$ and use the lower bound above to conclude $\lim\log f_3(m)/\log m=1/C$. This exponent identification already appears in the repository. The uniform and limiting coefficients at that exponent are the proposed strengthening.

## 7. An uncapped test for the projection exponent

[PR 87](https://github.com/Svyable/erdos-650/pull/87) formalizes the signed matching test in [FiniteMatchingExponent.lean](FiniteMatchingExponent.lean). For real $x$, the predicate $\mathrm{ProjectionBound}(x)$ is equivalent to $(2m-1)^x\le f_3(m)$ for all $m\ge2$. We now obtain the following alternative test as a written corollary.

$$
\boxed{\mathrm{ProjectionBound}(x)
\iff \forall m\ge5,\quad 2.2067(m-1)^x\le f_3(m).}
$$

Indeed [ProjectionExponent.lean](ProjectionExponent.lean) identifies the predicate with $x\le\alpha$, where $\alpha=1/C$ by §6. For $m\ge5$, the cap in §6 is inactive. We have $\alpha<4/7$ and $m/(m-1)^{4/7}$ is increasing there, since its logarithmic derivative is $(3m-7)/(7m(m-1))$. At $m=5$ the required strict inequality is $50000^7>22067^7\cdot4^4$. Thus §6 proves the forward direction by monotonicity in $x$. For the reverse direction, take logarithms, divide by $\log m$ and pass to the limit. This gives $x\le\alpha$.

At the limiting exponent, the two right-hand tests differ by a factor tending to $2.2067/2^\alpha$ in the required lower bound. The improved coefficient comes from the positions of the multiples in the window.

## Sources and scope

* [Problem 650](https://www.erdosproblems.com/650) and [van Doorn, Li and Tang](https://arxiv.org/abs/2603.28636) concern the original matching question at length $2N$.
* [Svyable's open-window definitions](https://github.com/Svyable/erdos-650/blob/main/research/f3-triangles/F3Nine.lean), [kit comparison](https://github.com/Svyable/erdos-650/blob/main/research/f3-crt-counterexample/GENERALIZED.md), [cut spectrum in PR 84](https://github.com/Svyable/erdos-650/pull/84), and [signed projections in PR 86](https://github.com/Svyable/erdos-650/pull/86) supply the local context.
* N. H. Katz and T. Tao, [Bounds on arithmetic projections, and applications to the Kakeya conjecture](https://arxiv.org/abs/math/9906097), §3.
* M. Lemm, [New Counterexamples for Sums-Differences](https://arxiv.org/abs/1404.3745), Proposition 1.1 and Theorem 2.1.
* A. Farnamfar, [A New Record for the Katz–Tao Sum–Difference Exponent](https://arxiv.org/abs/2611.19594), Theorem 1. This choice supplies explicit asymmetric weights. We make no claim that they are the best available.

The script checks the numerical tangents and the integer comparison for removing the cap. The five-term count, the real-window construction, the finite refinement in §4 and the algebraic transfer in §5 are checked in Lean. The entropy arguments and the deductions of the matching coefficients remain written proofs.
