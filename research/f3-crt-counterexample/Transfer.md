# Three-term differences and matching in long divisor windows

## The result

Let $D(A)$ be the set of all **nonzero signed** common differences of
three-term arithmetic progressions in a finite integer set $A$. Write $C$
for the infimum of $c>0$ for which $|D(A)|=O(|A|^c)$ uniformly over $A$,
and put $\alpha=1/C$. For a real number $w\ge3$, let $R_w(m)$ be the
largest number of distinct matches guaranteed from $m$ distinct labels in
$\{1,\ldots,N\}$ to their integer multiples in $(x,x+wN)$, for every $N$
and real $x\ge1$. A match consumes its label and its multiple.
Write $f_3=R_3$.

**Written theorem.** For any sequence $w_m\ge3$ and every $m\ge1$,
$$
 R_{w_m}(m)\ge\min\{m,2.27(m-1)^\alpha\},\qquad
 \liminf_{m\to\infty}R_{w_m}(m)/m^\alpha\ge2.5039.
$$
The cap is unnecessary for $m\ge5$. If $w_m<4$ for every $m$, these
statements use the exact exponent, since
$\log R_{w_m}(m)/\log m\to\alpha$ by the
[width theorem](https://github.com/Svyable/erdos-650/pull/91).
In particular for **each** such sequence and each $c>0$,
$$
 \boxed{
 \exists B>0\ \forall A,\ |D(A)|\le B|A|^c
 \quad\Longleftrightarrow\quad
 \forall m\ge5,\ R_{w_m}(m)\ge 2.27(m-1)^{1/c}.}
$$

The forward implication uses $1/c\le\alpha$ and the uniform bound.
For the converse, divide logarithms by $\log m$ and take the limit.
The same equivalence follows if the matching inequality holds only for
all sufficiently large $m$. The progression inequality holds at $C$,
as proved below.

This improves the coefficients $2.2067$ and $2.4039$ at the **same
optimal exponent** in [the prior proof](https://github.com/Svyable/erdos-650/pull/90).
The limiting estimate is a lower bound. It is unknown here whether the
normalized liminf is finite. Bounds at a smaller explicit exponent may
give a larger answer at particular sizes. The original
[length-$2N$ problem](https://arxiv.org/abs/2603.28636) is separate.
No claim of historical priority is made.

## Why implied constants disappear

For a finite set of integer pairs $G$, let $M$ be the maximum of the
numbers of first coordinates, second coordinates and sums. Let $s$ count
the distinct differences $x-y$. The connection between Erdős #1097 and
this projection problem was observed by
[Koishi Chan](https://www.erdosproblems.com/forum/thread/1097).
For clarity, here is the constant-sensitive version.

Given a bound $B|A|^c$ in #1097, take $j$ independent copies of $G$
and encode each coordinate string as an integer with sufficiently
separated digits. A base greater than twice the largest absolute value
of any entry of the coordinates, sums or differences, plus one, suffices.
The new profile has $s^j$ differences and its other three counts are
at most $M^j$. For each pair $(x,y)$ take
$(2x,x+y+L,2y+2L)$ with the same $L$ large enough to make all steps
positive. Their union has at most $3M^j$ points and realizes $s^j$
different steps. Taking $j$th roots of $s^j\le B(3M^j)^c$ gives
$s\le M^c$. Conversely, take the ordered endpoints of all progressions
in a nonempty $A$, including a diagonal pair. The difference count is
$1+|D(A)|$ and the projection counts are at most $|A|$. Hence
$$
 1+|D(A)|\le |A|^c\qquad(A\ne\varnothing).
$$
The projection tests are closed in $c$, so the endpoint works too.
This identifies $\alpha$ with the repository's
[kit exponent](https://github.com/Svyable/erdos-650/pull/86).
Together with the [signed test](https://github.com/Svyable/erdos-650/pull/87)
it gives the equivalent criterion $(2m-1)^{1/c}\le f_3(m)$ for every $m\ge2$.

## A stronger finite bound on the #1097 side

For a graph with $m>0$ distinct differences, endpoint budgets $a,a$ and
sum budget $b\le a$, one has
$$
 m^\alpha\le a^{2-2\alpha}b^{2\alpha-1}.
$$
Indeed take its $j$th power and tensor with a horizontal and a vertical
segment, each of length $d=\lceil(a/b)^j\rceil$ in number of points.
Differences multiply under separated digits. The endpoint budgets become
$a^jd$, the sum budget $b^jd^2$, and the difference count $m^jd^2$.
Apply the endpoint projection bound and take $j$th roots. Since
$\alpha\ge6/11$ by [Katz and Tao](https://arxiv.org/abs/math/9906097),
this gives $(m^\alpha)^{11}\le a^{10}b$.

For a set of $n\ge2$ integers containing a nonconstant progression,
every nonconstant midpoint avoids both extremes. Put the diagonal
at one such midpoint. We can use $a=n$ and $b=n-2$, giving
$$
 (1+|D(A)|)^\alpha
 \le n^{2-2\alpha}(n-2)^{2\alpha-1}
 \le n-2(2\alpha-1)\le n-2/11.
$$
The middle step is weighted AM–GM. The final bound also holds if $D(A)$
is empty. Thus no finite nontrivial set attains the signed endpoint
inequality including the diagonal.

## Where the matching coefficient comes from

Fix a subset of labels, and let $T$ be the union of its possible matches.
Set aside the label $N$ if present. Every remaining label has a hit in
the half-open middle third and the neighbors of any such hit are strictly
inside the window. Count the resulting labels, say $g$, using the first
middle hit in either direction. For fixed direction the endpoint difference
identifies the label.

Here is a direct product argument giving a coefficient of **2.0597**
without entropy. Let the left, middle and right counts in $T$ be $l,k,r$,
with $t=l+k+r$. Start on the smaller outer side, say $l\le r$. The first
endpoint is on that side, the second in its complement, and their sum
is twice a middle hit. Multiply the profile by its transpose. This gives
$g^2$ differences with endpoint budgets $a=l(k+r)$ and sum budget $b=k^2$,
where $4a+b\le t^2$. For $b\le a$ apply the previous estimate. For
$b\ge a$ tensor the $j$th power with the anti-diagonal of size
$\lceil(b/a)^j\rceil$. Its sum is constant. The same limit gives
$g^{2\alpha}\le a^\alpha b^{1-\alpha}$. In particular
$$
 g^{22\alpha}\le\max(a^{10}b,a^6b^5)\le(t/2.0597)^{22}.
$$
For the last inequality maximize $a^i b^{11-i}$ subject to $4a+b\le t^2$.
The maximum is $(i/44)^i((11-i)/11)^{11-i}t^{22}$ for $i=6,10$.
The empty family requires no estimate.

The stronger **written** bounds retain more geometry.

* [JointBound.md](JointBound.md) proves the coefficient 2.27. When the
  second endpoint falls in the initial half of the middle third, another
  triple fits entirely inside that third. The same projection theorem
  limits the number of these extra triples. A second estimate comes from
  applying Katz–Tao to the very same distribution.
* [FourHits.md](FourHits.md) proves the limiting coefficient 2.5039.
  A label with at most four hits obeys additional constraints on the
  locations of its endpoints. Five or more hits contribute a term of
  strictly smaller order. A centered block improves the finite error.
* [Sharpened.md](Sharpened.md) supplies an alternative calculation,
  including coefficients 2.2728 and 2.5059 if one uses
  [Farnamfar's preprint](https://arxiv.org/abs/2611.19594) for an upper
  bound on $C$. The preprint is an external input in that calculation.

For the last step of each bound, Hall's deficiency theorem gives a
minimizing label subset of size $s$ with $n=f_3(m)=t+m-s$.
If $n<m$, then $s-1\ge t>0$. For any of the upper bounds $s-1\le B(t)$
here, $B(u)/u$ is increasing for $u>0$. It follows that
$B(n)\ge(n/t)(s-1)\ge s-1+n-t=m-1$. Larger windows retain every match.

## What a failure of either proposed coefficient would require

[SingleMiddle.lean](SingleMiddle.lean) formalizes the following restriction.
Take labels strictly below $N$. Count a label once in $s$ if its first
multiple strictly above $x+N$ has successor strictly above $x+2N$.
For $t$ marks covering the menus of these labels, $t\ge2.5466s^\alpha$.
Indeed the endpoints now land in opposite outer intervals. For region
sizes $l,k,r$, multiplying the projection by its transpose bounds the
endpoint counts by $lr$ and the sum count by $k^2$. Apply the balanced
projection theorem, $lr\le((l+r)/2)^2$, and weighted AM–GM.

If the capped bound at $m$ fails, the theorem `repeat_witness` produces
a nonempty family of $g\le m$ labels strictly below $N$ covered by
$t\le\min(g,f_3(m))$ marks, with $t<c g^\alpha$. For $c=2.27$ it forces
$6s<5g$. For $c=2.5039$ it forces $37s<36g$. The latter restriction
applies to failures of the stronger finite inequality, including any
eventual subsequence bounded strictly below the proposed limit.
The two density tests do not exclude all possible witnesses.

Conversely, `coefficient_ceiling` shows that any **uncapped** coefficient
valid from $m=5$ must be below $2.35$, using $f_3(5)\le5$ and
$\alpha\ge6/11$. This upper bound does not apply to the liminf.

## A joint count for the limiting coefficient

The Lean theorem `uniform_width_limit` in [JointLimit.lean](JointLimit.lean)
gives, for every sequence of widths $w_m\ge3$ and every real $c<2.24$,
$$
 c m^\alpha\le R_{w_m}(m)\quad\text{for all sufficiently large }m.
$$
This is an unconditional lower bound on the liminf. It does not assert
the eventual inequality at the endpoint itself. The written targets
$2.27$ at finite sizes and $2.5039$ in the limit remain stronger.

### Why the two classes can be combined

For a covering set of $t$ marks, write $2y$ for its number of middle marks
and $2x=t-2y$. The middle interval is open on the left and closed on the
right. Group the labels below $N$ according to whether their menus hit
this interval once ($s$), twice ($d$), or at least three times ($h$).

A double hit has one point in each half. Otherwise another step fits
before or after the pair inside the middle interval. The predecessor and
successor lie outside it on opposite sides. This gives two triples per
label, with projection costs $(l,b,a)$ and $(a,r,b)$ for outer counts
$l,r$ and inner half counts $a,b$. Take their product and then the
product with its transpose. Applying the balanced projection theorem
and $lr\le x^2$, $ab\le y^2$ gives the second line below. The first
comes from taking a single triple and its transpose.
$$
\begin{aligned}
 s^{22\alpha}&\le\max\{x^{12}(2y)^{10},x^{20}(2y)^2\},\\
 d^{44\alpha}&\le\max\{x^{12}y^{32},x^{20}y^{24}\}.
\end{aligned}
$$
[JointProfile.lean](JointProfile.lean) keeps the **same** $x,y$ in both
lines. Maximizing them independently loses the gain.

For $t>0$, subdivide $2y/t$ at the following thousandths
$$
 0,187,250,352,525,546,562,577,595,624,1000.
$$
For each monomial of degrees $(i,j)$, clamp $j/(i+j)$ to the current
interval. Weighted AM–GM at that density gives $S s^\alpha\le t$ and
$D d^\alpha\le t$. The Lean certificate checks the linear inequalities
and rational powers directly, also covering zero coordinates.
Using the existing fifteen-point certificate $\alpha<9/16$, choose
$0<p<1$ with
$$
 2.24^{16}\le\min(S^{16}p^9,D^{16}(1-p)^9).
$$
Failure of $2.24(s+d)^\alpha\le t$ would imply both $s<p(s+d)$ and
$d<(1-p)(s+d)$, a contradiction.

### Removing the third and later hits

[MiddleMultiplicity.lean](MiddleMultiplicity.lean) transfers the signed
[FiveTerms.lean](FiveTerms.lean) bound to natural labels and obtains
$729h^4\le t^7$. [MixedWitness.lean](MixedWitness.lean) then gives
$h^{64}\le 3^{16}m^{63}$ whenever $t<3m^\alpha$.
Hall deficiency supplies at least $m-f_3(m)$ labels after erasing $N$.
Along a failing sequence, both $h$ and $f_3(m)$ are $o(m)$, so the
surviving count divided by $m$ tends to one.
[LimitReduction.lean](LimitReduction.lean) proves this transfer using
explicit inequalities.

For the written $2.5039$ target, `limit_of_two_hit_band` leaves one
premise. With $g=s+d$ sufficiently large, it suffices to prove the local
estimate in the strict range $29g<1000d<527g$. For the uniform $2.27$
target, `mixed_witness` forces $1000s<816g$ and $1000d<442g$ with
$g=s+d+h$. The finite problem must still account for $h$.
