# A uniform coefficient from the two middle halves

**Written proof with exact checks of the numerical inequalities.** We use the
optimal exponent $\alpha=1/C$ and the strict open $3N$ matching convention of
[TwoCuts](TwoCuts.md). The result is

$$
 f_3(m)\ge\min\{m,2.27(m-1)^\alpha\}\qquad(m\ge1).
$$

The cap is inactive for $m\ge5$. As in TwoCuts §7, the criterion
$\mathrm{ProjectionBound}(x)$ is therefore equivalent to the inequalities
$2.27(m-1)^x\le f_3(m)$ for all $m\ge5$. This improves the coefficient at
the optimal exponent, leaving its numerical value open.

## Two small entropy tests

Use natural logarithms throughout, with $h$ denoting binary entropy in nats.
By the separation argument of TwoCuts §6 there is a single $v\in[3/11,5/11]$
such that, for $c=1-2v$ and all finitely supported integer pairs,

$$
 \alpha H(X-Y)\le v(H(X)+H(Y))+cH(X+Y).
$$

Apply it to $(0,0),(0,1),(1,0)$ with probabilities $.82,.09,.09$.
Thus

$$
 \alpha\,[h(.18)+.18\log 2]\le h(.18)-2v[h(.18)-h(.09)].
$$

The right side decreases in $v$. Since $\alpha\ge6/11$ by Katz–Tao, we
obtain $v<.43296$. The same test gives the following additional bounds.

| If $v$ is at least | Then $\alpha$ is below |
|---|---|
| .427 | .549 |
| .4304 | .547 |

For the cap, give $(-1,1),(1,-1),(0,1),(1,0),(0,0)$ probabilities
$(3,3,22,22,50)/100$. The marginal, sum and difference distributions have
masses $(3,25,72)/100$, $(44,56)/100$ and $(3,3,22,22,50)/100$ up to permutation.
Their entropies imply $\alpha<.563$. Now $5^{1000}>2.27^{1000}4^{563}$,
and $m/(m-1)^{.563}$ increases for $m\ge5$.

## A second triple for a label with two hits in one half

Retain the experiment of TwoCuts §2. Let $T$ be the union of multiples of a nonempty Hall subfamily in the window. Write $t=|T|$ and $zt=|M|$ for $M=T\cap (x+N,x+2N]$. Pick one of $g>0$ labels below $N$ in the subfamily
uniformly. Choose independently one of the two traversal directions with equal
probability. Use the predecessor $X$, first middle hit $Z$ and successor $Y$,
in traversal order. Write $q$ for the probability of multiple middle hits,
and $w$ for the probability that $Y$ lies in the **initial half** of $M$ in
this traversal. This last probability is unconditional, so $0\le w\le q$.
We use the two half-open halves from TwoCuts, including the shared boundary
in the left half.

Fix one direction. Each label counted by $w$ has at least two hits in the
initial half, so its step is strictly less than $N/2$. There is therefore a
hit in the opposite half as well. Center a new triple at the **last** hit of
the initial half. Its predecessor is in that half and its successor in the
opposite half. If the two halves have $a,b$ marks in traversal order, apply
the entropy test to the endpoints, taking a uniform label from this class.
Differences are distinct, while sums are twice the middle hits. The number
of labels in the class is at most $(a^{1-v}b^v)^C$, also valid for the
empty class. Reverse the traversal and average. The power mean inequality
for $C\le2$ gives

$$
 (wg)^{1/C}\le
 \left(\frac{a^{2-2v}b^{2v}+b^{2-2v}a^{2v}}2\right)^{1/2}
 \le\frac{a+b}2=\frac{zt}2.
$$

Indeed the average inside the square root is convex and symmetric in $v$.
At either endpoint of $[1/4,3/4]$ it is $\sqrt{ab}(a+b)/2$. Zero counts
follow directly.

## The constrained entropy bound

Put $r=g^\alpha/t$. Return to the original triple. Given the traversal
direction, reveal which of the opposite outer part, opposite middle half,
or initial middle half contains $Y$. The average class probabilities are
$1-q,q-w,w$, and the average support bounds are $t(1-z)/2,tz/2,tz/2$.
The contribution of a class of probability $p$ with at most $s$ marks is
bounded by $p\log(s/p)$. Joint concavity allows averaging **both** $p$ and
$s$ over the directions, even if the two probabilities differ. A zero
probability contributes zero. Using the same $X$ and $Z$ estimates as in
TwoCuts §2, we get

$$
\begin{aligned}
 \log r&\le L_v(q,w,z),\\
 L_v&=-\log2+vH(1-q,q-w,w)+c\,h((1-q)/2)\\
 &\quad +v(2-q)\log(1-z)+(c+vq)\log z.
\end{aligned}
$$

Here $H$ denotes entropy of the displayed probability vector. We claim
$r\le1/K$ for $K=2.27$. At $v\in[3/11,.427]$ this follows already from
the unconstrained TwoCuts §3 bound, maximizing the three-class entropy at
$w=q/2$. The two endpoint checks suffice because $L_v$ is affine in $v$.

For $v\in[.427,.4304]$ take $A=.549$, and for $v\in[.4304,.43296]$ take
$A=.547$. Thus $\alpha\le A$. If $r>1/K$, the second triple gives

$$
 w\le(Kz/2)^{1/A}.
$$

Indeed $w^\alpha r\le z/2$, and for $Kz/2\ge1$ the bound is automatic.
This relaxation holds throughout each subinterval. On the first one
we again check $L_v$ at the two endpoints of the interval.

## Combining the two projection bounds on the same family

On the last subinterval set $l=.4304$, $u=.43296$ and $G=\log g$.
Because the upper estimate on $\alpha$ from the three-atom test is affine
and strictly below $.547$ at $l$ and $6/11$ at $u$, it gives

$$
 0\le\alpha-6/11\le(.547-6/11)\frac{u-v}{u-l}.
$$

If $G\le30$, apply the classical weighted Katz–Tao inequality of
TwoCuts §1 to the same triples. Its normalized weights are
$(4/11,4/11,3/11)$ and it gives

$$
 \log r\le L_{4/11}(q,w,z)+(\alpha-6/11)G.
$$

Taking nine tenths of the original bound and one tenth of this one yields

$$
 \log r\le L_{v'}(q,w,z)+3(.547-6/11)\frac{u-v}{u-l},
 \qquad v'=\frac{9v+4/11}{10}.
$$

The right side remains affine in $v$, so it suffices to check the two
endpoints with the same constraint $w\le(Kz/2)^{1/A}$.

If $G>30$, each label contributing to $w$ has at least three middle hits.
The five-term count of TwoCuts §4 gives
$wg\le z\sqrt{1-z}\,t^{7/4}/2$. Since $t<K g^\alpha$ under the assumption
$r>1/K$, we have the additional restriction

$$
 w\le D z\sqrt{1-z},\qquad
 D=\tfrac12 K^{7/4}\exp\big(-30(1-7A/4)\big).
$$

Here use the original $L_v$ at both endpoints.

## Certificate for each endpoint

Write $s$ for the weight in the particular bound on $\log r$, either
$v$ or $v'$, and $b$ for its additive correction, zero except in the
mixed case. The function $L_s+sz^2/2$ is jointly concave. To see this, group
the three-class entropy with the terms
$s(1-q)\log(1-z)+sq\log z$. These are three jointly concave contributions
$s p\log(y/p)$ with the corresponding $y$ values $1-z,z,z$. The remaining
$z$ terms are $s(\log(1-z)+z^2/2)+(1-2s)\log z$, also concave.

At a rational interior test point $(q_0,w_0,z_0)$ set
$\beta=\partial_w L_s=s\log((q_0-w_0)/w_0)>0$.

* For the constraint $w\le(Kz/2)^{1/A}$, check
  $(Kz_0/2)^{1/A}\le w_0$ and $\beta w_0\le As z_0^2$.
  Since $1/(2A)<1$, tangency in $z^2$ gives
  $w-w_0\le w_0(z^2-z_0^2)/(2A z_0^2)$.
  In the supporting plane estimate for $L_s+sz^2/2$ the net coefficient
  of $(z-z_0)^2$ is thus nonpositive. Put $B=w_0/(A z_0)$.
* For the constraint $w\le D z\sqrt{1-z}$, check
  $D z_0\sqrt{1-z_0}\le w_0$. The function $z\sqrt{1-z}$ is concave.
  Taking its tangent after rescaling to value $w_0$ at $z_0$ gives
  $w-w_0\le B(z-z_0)$ with $B=w_0(2-3z_0)/(2 z_0(1-z_0))$.

Both cases give

$$
 L_s(q,w,z)\le L_s(q_0,w_0,z_0)
 +\partial_q L_s\,(q-q_0)
 +\left(\partial_z L_s+\beta B\right)(z-z_0).
$$

Both derivatives on the right are evaluated at the test point. The script
checks that this affine expression plus $b+\log K$ is strictly negative
at the four corners $(q,z)\in\{0,1\}^2$. Thus $r>1/K$ is impossible.

The six points are in [check_joint.py](check_joint.py), as integers scaled
by $10^7$. It uses the exact rational log enclosure of
[check_sharpened.py](check_sharpened.py), with no optimization needed for
verification. Run `python3 check_joint.py`. The interval checks cover the
numerical inequalities. The rest of the argument is a written proof.

Finally $g\le (t/K)^C$ for every Hall subfamily after removing label $N$ if
present. Applying the Hall transfer from TwoCuts §5 proves the result.
