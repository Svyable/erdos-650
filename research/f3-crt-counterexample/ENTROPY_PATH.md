# No finite entropy witness attains the three-projection exponent

**Status.** The nonattainment argument for general probability laws below is a
written proof. [verify_path.py](verify_path.py) separately certifies the
numerical comparisons by integer and rational arithmetic. The local search
that suggested the weights is unnecessary for verification.

For a finitely supported pair of real random variables write

$$
D=H(X-Y),\qquad M=\max\{H(X),H(Y),H(X+Y)\},\qquad R=D/M
$$

using natural logarithms and assuming $M>0$. Write $C_{3b}$ for the
[three-projection constant](https://teorth.github.io/optimizationproblems/constants/3b.html).
The best exponent is valid for every finite set. The issue here is
whether any one finite example achieves equality at that exponent.

## Strict improvement for every finite law

**Theorem.** If the law has $m$ atoms and $X+Y$ is nonconstant, let $\eta$
be the smallest positive atom mass among the three marginal laws of
$X,Y,X+Y$. There is a finite law with ratio at least

$$
R+\frac{\eta^{11}(1-\eta^{11})}{12\log(m+1)}.
$$

In particular no finite law maximizes the ratio. This holds for integer
pairs as well. A law with rational weights admits an improvement with
rational weights.

**Why the entropy constant is the set constant.** For a finite set of
pairs, choose one representative per difference and give the representatives
equal mass. The entropy ratio dominates the corresponding log-cardinality
ratio. Conversely, for a rational law, form all words with the given joint
frequencies at lengths $N$ divisible by the common denominator. The image
under any coordinatewise projection consists of all words of the induced
frequencies. To lift such a word, allocate the positions in each output
bin to the joint atoms in that bin in the prescribed counts. Thus for a
projected law $q$ the image size is $N!/\prod_i (Nq_i)!$. Its log divided
by $N$ tends to $H(q)$ by Stirling's formula. A single integer radix can
encode these vector examples as scalars. For each of the four finite
images, each unwanted collision excludes only finitely many radices as
the roots of a nonzero polynomial. Approximation by rational weights and
continuity handle arbitrary finite laws. This is the classical argument
of Ruzsa, as in [Lemm, Proposition 1.1](https://arxiv.org/pdf/1404.3745)
and [Green–Ruzsa, §2](https://doi.org/10.1007/s10998-018-0270-z).
Consequently $R\le C_{3b}\le 11/6$ by
[Katz–Tao, Theorem 1.1 (4)](https://arxiv.org/pdf/math/9906097).

**A new difference using old values.** Write $s_-,s_+$ for the least
and greatest sums, $x_+$ for the greatest first coordinate, and $y_-$
for the least second coordinate. Consider the two points

$$
(s_+-y_-,y_-),\qquad (x_+,s_--x_+).
$$

Their differences add up to $2(x_+-y_-)+(s_+-s_-)$, strictly greater
than twice the old maximum difference. Choose a point with a difference
above that maximum. Its sum and at least one endpoint are old values.

**Perturbation.** Give the new point mass $\varepsilon=\eta^{11}$ and
multiply all prior masses by $1-\varepsilon$. Write $h$ for the binary
entropy at $\varepsilon$, $L=\log(1/\eta)$, and primes for the new law.
Disjointness gives

$$
D'=(1-\varepsilon)D+h.
$$

For every projection landing at an old value $z$ of mass $p_z$, its
entropy after perturbation is at most
$(1-\varepsilon)H+\varepsilon\log(1/p_z)$, by evaluating cross entropy
against its old distribution. The other endpoint costs at most
$(1-\varepsilon)H+h$ by retaining the mixture indicator.

**Balancing the endpoints.** Take the product of the perturbed law with
its transpose and encode with a common radix as above. The difference
entropy is $2D'$ and the two endpoint entropies both equal
$H(X')+H(Y')$. The ratio is therefore $D'/B$ with

$$
0<B=\max\left\{\tfrac12(H(X')+H(Y')),H(X'+Y')\right\}
\le (1-\varepsilon)M+\tfrac12(h+\varepsilon L),
$$

since $h\ge\varepsilon L$. Using $R\le11/6$ gives

$$
D'-RB\ \ge\ h-\tfrac{R}{2}(h+\varepsilon L)
\ \ge\ \frac{h-11\varepsilon L}{12}
\ =\ -\frac{(1-\varepsilon)\log(1-\varepsilon)}{12}
\ \ge\ \frac{\varepsilon(1-\varepsilon)}{12}.
$$

Now $B\le\log(m+1)$ since each perturbed marginal has at most $m+1$
atoms. This proves the stated gain. In the remaining case of a constant
sum, $R=1$, beaten by the uniform law on $(0,1),(1,0),(1,1)$. Thus every
finite entropy ratio lies strictly below $C_{3b}$.

**Uniform separation at fixed support size.** For each fixed $m\ge2$,
the supremum over laws on at most $m$ atoms is strictly below $C_{3b}$.
Indeed, on $m$ labelled points, the four projections induce only finitely
many quadruples of partitions. Passing to a subsequence fixes those
partitions and gives a limiting probability vector, possibly with zeros.
Any one realization of the partitions realizes the limit as well.
If $M>0$ there, the conclusion follows from continuity and strictness.

If $M=0$ at the limit, the laws converge to a point mass since the
two endpoints together identify each atom. Let $t$ denote the total
mass off the heaviest atom. Every other atom changes at least two of
the three values $X,Y,X+Y$. Thus the probabilities of leaving the
three corresponding bins sum to at least $2t$. Each bin outside those
three has mass at most $t$, so $M\ge (2t/3)\log(1/t)$. Meanwhile
$D\le h(t)+t\log(m-1)$ by conditioning on the heaviest atom. Hence
$\limsup R\le3/2$, strictly below the uniform three-point example above.
Consequently the support size of any sequence approaching $C_{3b}$
must tend to infinity.

## A 15-point rational example

For each integer $-7\le i\le7$ take

$$
(x_i,y_i)=\left(1+\lfloor i/2\rfloor,\ 1+\lfloor-i/2\rfloor\right).
$$

Its difference is $i$ and its sum is 1 or 2. The mass of each point is
the entry of **FIFTEEN** at index $|i|$ divided by $10^{100}$.
The two outer points each have mass about $6.898\times10^{-68}$.
The checker proves

$$
C_{3b}>
1.77898884142069354980519388747728947511000857746831035126181630976374130109562518065864398249347.
$$

The construction continues the support used by
[Mosaic Intelligence](https://github.com/teorth/optimizationproblems/pull/92).
[Y. Lin's remark in PR 185](https://github.com/teorth/optimizationproblems/pull/185)
already described a gain of about $4.07\times10^{-35}$ by optimizing the
13 original weights, along with a multiplier criterion for adding points.
The 15-point gain beyond the optimized local 13-point value is much
smaller. All three ratios agree to 34 decimal places after truncation.

The 15-point law beats the posted Mosaic law by more than
$4\times10^{-35}$ and every law in the following 13-point region by
more than $6.6\times10^{-68}$. On the path $-6\le i\le6$ set
$c_i$ to **CENTER** at index $|i|$ divided by $10^{130}$. Impose
$|p_i-c_i|\le 10^{-3}c_i$ for every atom. The region contains Mosaic's
law and permits asymmetric weights. The comparison is local. No global
13-point optimum or historical priority is asserted.

## Verifying the local comparison

Run `python3 -I verify_path.py`. Every logarithm is enclosed after scaling
to $1\le u\le2$ using the positive series
$\log u=2\sum_{k\ge0} t^{2k+1}/(2k+1)$ with $t=(u-1)/(u+1)$.
After $N$ terms the remainder is at most $9^{-N}$. All arithmetic for the
series is rounded outward on the grid $2^{-512}\mathbb Z$.

For the local upper bound, let $A_j$ be the incidence matrix taking atom
weights to the $j$th projected weights. Fix nonnegative rational weights
$w_j$ of sum $C$ given in the checker, and define

$$
Q(p)=H(p)-\sum_j w_j H(A_jp).
$$

As the difference is injective, $D-CM\le Q(p)$. The negative Hessian is

$$
-\nabla^2 Q(p)
=\operatorname{diag}(1/p_i)
-\sum_j w_j A_j^T\operatorname{diag}(1/(A_jp)_k)A_j.
$$

Each marginal bin has relative error at most $r=10^{-3}$. Replace the
first reciprocals by $1/((1+r)c_i)$ and the subtracted reciprocals by
$1/((1-r)(A_j c)_k)$ to obtain a lower bound in semidefinite order.
Subtract $10^{-3}\operatorname{diag}(1/c_i)$. The checker rounds each
positive diagonal contribution down and each subtracted rank-one
coefficient up. It then verifies positive definiteness on the simplex
tangent space by Sylvester's criterion with exact integer elimination.

Let $g_i=-\log c_i+\sum_j w_j\log(A_jc)_{j(i)}$ where $j(i)$ is the
output bin of atom $i$. Then $Q(c)=\sum_i c_i g_i$ and $g$ differs from
the gradient at $c$ by a constant vector. Taylor's theorem gives

$$
Q(p)\le\sum_i c_i(g_i+r|g_i|)
-\frac{10^{-3}}{2}\sum_i\frac{(p_i-c_i)^2}{c_i}.
$$

The checker bounds the first sum from above by $T$ using the log
intervals. Since $1/4<M\le13$ in this box, $T<10^{-95}/4$ gives the
upper bound $R<C+10^{-95}$. The ratio at the center exceeds
$C-10^{-95}$. At the relative boundary at least one squared term
contributes $r^2\min_i c_i$ or more, putting the boundary below that
lower bound. Thus the maximum on the compact region is interior.
