# Counting hits in each half of the middle interval

**Written proof for the open $3N$ variant of Erdős #650.** This supplements [TwoCuts.md](TwoCuts.md), especially §§2 and 6. The accompanying [rational checker](check_sharpened.py) verifies the numerical inequalities. The entropy and matching arguments are written proofs.

Let $f_3(m)$ be the minimum possible maximum size of a matching from $m$ distinct labels in $\{1,\ldots,N\}$ to distinct positive multiples in $(x,x+3N)$, over integers $N\ge m$ and real $x\ge1$. Let $C$ be the least exponent such that for every nonempty finite set of integer pairs the number of differences is at most $B^C$, where $B$ is the largest of the numbers of first coordinates, second coordinates and sums. Write $\alpha=1/C$.

For every $m\ge1$ we obtain
$$
\boxed{f_3(m)\ \ge\ \min\{m,\,K(m-1)^\alpha\},\qquad
\liminf_{m\to\infty}\frac{f_3(m)}{m^\alpha}\ \ge\ K_0.}
$$

| Upper bound used for $C$ | $K$ | $K_0$ |
| --- | ---: | ---: |
| [Katz and Tao](https://arxiv.org/abs/math/9906097), $11/6$ | 2.2675 | 2.4937 |
| [Farnamfar, Theorem 1](https://arxiv.org/abs/2611.19594), $209357544569848128/114631769327023765$ | 2.2728 | 2.5059 |

Both rows use the **exact** exponent $\alpha$ in the conclusion. The second takes the cited theorem as an external input. The earlier intrinsic constants in [TwoCuts §6](TwoCuts.md) were $2.2067$ and $2.4039$. Here a three-point probability law constrains the weights in the optimal projection inequality. A second use of that inequality counts the labels on which the half containing a neighboring multiple fails to predict the orientation.

## 1. The connection with Erdős #1097

For a finite set $A\subset\mathbb Z$ let $D(A)$ be the number of **positive** common differences of three-term arithmetic progressions in $A$. The set of ordered endpoint pairs with midpoint in $A$ has $2D(A)+1$ differences for $A\ne\varnothing$ and all three projection sizes at most $|A|$. Thus
$$
2D(A)+1\le |A|^C .
$$
Conversely, suppose $D(A)\le L |A|^p$ for every finite $A$, with fixed $L,p>0$. For a finite set of pairs having $d$ differences and projection sizes at most $B$, take its $j$-fold product and encode the coordinates as integers in a sufficiently large base, preserving sums and differences. Every encoded pair $(a,b)$ gives the progression $(2a,a+b+T,2b+2T)$ for a common integer $T$ chosen so all steps are positive. The union has size at most $3B^j$ and supports $d^j$ different steps. Taking $j$th roots in $d^j\le L(3B^j)^p$ and letting $j$ tend to infinity gives $d\le B^p$. Hence $C$ is also the least power in a big-O upper bound for #1097. This is the sums–differences equivalence [discussed by Koishi Chan](https://www.erdosproblems.com/forum/thread/1097) with constants removed by powers.

## 2. Testing the optimal weights

Use natural logarithms throughout. Let $h(s)=-s\log s-(1-s)\log(1-s)$, with $0\log 0=0$. By the type and separation arguments of [TwoCuts §§1 and 6](TwoCuts.md), there is a single $v$ such that for every finitely supported integer pair $(X,Y)$,
$$
\frac{H(X-Y)}{C}\le vH(X)+vH(Y)+(1-2v)H(X+Y).
\tag{1}
$$
Recall that $2Cv\ge1$ by taking $Y=-X$ and that $7/4<C\le11/6$ by [Lemm](https://arxiv.org/abs/1404.3745) and Katz–Tao.

For any upper bound $P$ on $C$, put masses $p,(1-p)/2,(1-p)/2$ at $(0,0),(0,1),(1,0)$ respectively. Equation (1) gives
$$
\frac{h(p)+(1-p)\log 2}{P}
\le h(p)+2v\{h((1-p)/2)-h(p)\}.
\tag{2}
$$
The right side decreases in $v$ for $p=0.82,0.80$ and increases for $p=0.02$. The checker verifies a strict violation of (2) at each tested endpoint below. The first lower endpoint follows directly from $2Cv\ge1$.

| Input | Lower endpoint $v_-$ | Test $p$ | Upper endpoint $v_+$ | Test $p$ |
| --- | ---: | ---: | ---: | ---: |
| Katz–Tao | $3/11$ | — | 0.43296 | 0.82 |
| Farnamfar | 0.2753 | 0.02 | 0.42925 | 0.80 |

In either case $v\in[v_-,v_+]$. The endpoints need not satisfy (1).

The same laws control $\alpha$ as a function of $v$. Divide the right side of (2) by $h(p)+(1-p)\log 2$ and call the resulting affine function $L_p(v)$. Taking $P=C$ in (2) shows $\alpha\le L_p(v)$. For each upper-endpoint test the checker verifies $-1<L'_p<0$ and $L_p(v_+)<1/P$. It follows that
$$
\alpha\le 1/c + v_+-v,
\qquad c=
\begin{cases}
11/6 & \text{for Katz–Tao},\\
42/23 & \text{for Farnamfar}.
\end{cases}
\tag{2a}
$$
Here $c\le P$ is a convenient rational for the power comparisons.

## 3. Counting the prediction errors

For a subfamily $S$ of labels, let $T$ be its union of multiples in the window, $t=|T|$, and $M=T\cap(x+N,x+2N]$. Set $k=|M|$, $z=k/t$. Split $M$ into left and right halves at $x+3N/2$, assigning equality to the left. Denote their sizes by $\ell,r$.

Choose any nonempty family of $g$ labels in $S$ below $N$. Then $0<z<1$. Choose a label $d$ uniformly and independently choose a fair sign $J$. For $+$ let $Z$ be the first middle hit and $(X,Y)=(Z-d,Z+d)$. For $-$ take the last middle hit and $(X,Y)=(Z+d,Z-d)$. Thus the starting half for $+$ is left and for $-$ is right. Each label has at least one middle hit. Both neighbors of every middle hit are in the open window since $d<N$. In particular $X$ is always outside $M$.

Let $q$ be the probability that the label has multiple middle hits. Such a label has a hit in each half because the counts of multiples in adjacent half-open intervals of equal length differ by at most one. Define
$$
 w=\Pr(\text{multiple middle hits and }Y\text{ lies in the starting half}).
$$
The event in this definition is exactly that the starting half contains at least two hits. Each such label and sign admits a second triple lying entirely in $M$. Take the last hit of the starting half in the direction of travel as center. Its predecessor in that direction lies in the starting half and its successor lies in the opposite half.

For a fixed sign, apply (1) to the endpoints of these second triples, choosing the qualifying labels uniformly. The endpoint differences are distinct, and the sums are twice the centers. The number of qualifying labels for $+$ is at most $\ell^{C(1-v)}r^{Cv}$, with the exponents interchanged for $-$. This is immediate for empty sign classes as well. Consequently
$$
wg\le (\ell r)^{Cv}\frac{\ell^{C-2Cv}+r^{C-2Cv}}2
\le (k/2)^C .
\tag{3}
$$
The last step uses AM–GM and concavity of $s^{C-2Cv}$, since $0<C-2Cv\le C-1<1$.

## 4. The entropy estimate

Apply (1) to the original triples for each sign and average. Given $J$, the difference is uniform on $g$ values. The sum is $2Z$. With $o=t-k$, we have
$$
\begin{aligned}
H(X\mid J)&\le \log(o/2),\\
H(Y\mid J)&\le h(q)+(1-q)\log(o/2)+q\{\log(k/2)+h(w/q)\},\\
H(Z\mid J)&\le \log(k/2)+h((1-q)/2).
\end{aligned}
$$
Use zero for $qh(w/q)$ at $q=0$. For the first line average the logs of the two outer sizes. For the second, disclose whether there are multiple middle hits. With one hit the opposite outer side contains $Y$. With multiple hits, guess $J$ from $Y$ by guessing the opposite of its half. The error probability is $w/q$ and the error indicator together with $Y$ determines $J$. The sign is still fair conditional on multiple hits. Hence on this event $H(Y\mid J)\le \log k-\log 2+h(w/q)$, even when the two sign classes have unequal error rates. For the last line guess the starting half from $Z$. The guess succeeds on every multiple-hit label and half the time otherwise.

Write $a=1-2v$ and $\beta=a+vq$. We obtain
$$
\begin{aligned}
 C^{-1}\log g-\log t &\le F_v(q,w,z),\\
 F_v&=-\log 2+a h((1-q)/2)+v\{h(q)+qh(w/q)\}\\
 &\qquad+\beta\log z+(1-\beta)\log(1-z).
\end{aligned}
\tag{4}
$$

To show $g\le(t/K)^C$, suppose the contrary. Write $R=Kz/2$. We claim that
$$
 w\le R^c+v_+-v.
$$
This holds immediately for $R\ge1$. For $0<R<1$, (3) gives $w\le R^{1/\alpha}$. The function $s\mapsto R^{1/s}$ is increasing and has derivative $y e^{-y}/s$ for $y=-\log(R)/s$. The derivative is below one for $s\ge1/2$ since $y e^{-y}\le1/e$. Applying (2a) proves the claim.

For $\lambda\ge0$ set
$$
 G_v=F_v+\log K+\lambda\{(Kz/2)^c+v_+-v-w\}.
\tag{5}
$$
We bound $G_v$ on two intervals of weights. Use $\lambda=0$ on $[v_-,0.425]$ and a fixed positive $\lambda$ on $[0.425,v_+]$. For each fixed $\lambda$ equation (5) is affine in $v$, so it suffices to test the two endpoints of each interval. At the actual $v$ the penalty is nonnegative. Thus $G_v<0$ implies $F_v+\log K<0$, a contradiction. When the family has at most two middle hits per label, $w=0$. For that restricted family we use (5) with $K_0$ and $\lambda=0$ on the entire interval, without needing (3).

## 5. Verification by tangents

The function $G_v$ is concave on $0\le w\le q\le1$, $0<z<1$ for the parameters below. Indeed, the terms
$$
v\{h(q)+q\log z+(1-q)\log(1-z)\}
$$
are minus $v$ times the relative entropy between Bernoulli laws, jointly concave by the log-sum inequality. The perspective $qh(w/q)$ is concave. The midpoint entropy is concave as well. The remaining nonlinear part is
$$
 a\log z+v\log(1-z)+\lambda(Kz/2)^c.
$$
Its second derivative times $z^2$ is
$$
-a-vz^2/(1-z)^2+\lambda c(c-1)(K/2)^cz^c.
$$
The last coefficient is below $0.25$. For $z\le1/2$ the positive term is below $0.125<a$, and for $z\ge1/2$ we have $a+vz^2/(1-z)^2\ge a+v>0.25$.

Each row gives a tangent point. All decimals in the tables are exact rationals. In the unrestricted rows with $\lambda=0$ take $w_*=q_*/2$. A dash in the $z_*$ column denotes $\beta(q_*)$.

| Input | Coefficient | $v$ | $q_*$ | $w_*$ | $z_*$ | $\lambda$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Katz–Tao | 2.2675 | $3/11$ | 0.528288 | $q_*/2$ | — | 0 |
| Katz–Tao | 2.2675 | 0.425 | 0.475049 | $q_*/2$ | — | 0 |
| Katz–Tao | 2.2675 | 0.425 | 0.47340854 | 0.20114470 | 0.38270532 | 0.12866751 |
| Katz–Tao | 2.2675 | 0.43296 | 0.45928045 | 0.19576680 | 0.36237526 | 0.12866751 |
| Katz–Tao, restricted | 2.4937 | $3/11$ | 0.391154 | 0 | — | 0 |
| Katz–Tao, restricted | 2.4937 | 0.43296 | 0.215802 | 0 | — | 0 |
| Farnamfar | 2.2728 | 0.2753 | 0.529146 | $q_*/2$ | — | 0 |
| Farnamfar | 2.2728 | 0.425 | 0.475049 | $q_*/2$ | — | 0 |
| Farnamfar | 2.2728 | 0.425 | 0.47283778 | 0.20573296 | 0.37788042 | 0.11095143 |
| Farnamfar | 2.2728 | 0.42925 | 0.46569188 | 0.20291966 | 0.36740602 | 0.11095143 |
| Farnamfar, restricted | 2.5059 | 0.2753 | 0.390628 | 0 | — | 0 |
| Farnamfar, restricted | 2.5059 | 0.42925 | 0.224482 | 0 | — | 0 |

Evaluate the affine tangent at $(q,w)\in\{(0,0),(1,0),(1,1)\}$ and $z\in\{0,1\}$. In the restricted rows take the tangent on the face $w=0$ and omit $(1,1)$. All 64 tangent values are below $-10^{-6}$. Hence $G_v<0$ throughout by concavity. Only the tangent is evaluated at $z=0,1$.

The checker uses the entropy tangent $-\sum_i p_i\log p_{*,i}$ for a probability vector $p$ at $p_*$. Here $h(q)+qh(w/q)$ is the entropy of $(1-q,q-w,w)$. It encloses logarithms by reducing to $1\le x\le2$ and summing $2\sum_{i=0}^{17}y^{2i+1}/(2i+1)$ with $y=(x-1)/(x+1)$ and remainder at most $2y^{37}/(37(1-y^2))$. Integer-power comparisons bound the fractional powers. Run `python3 check_sharpened.py` for the exact arithmetic checks.

## 6. From the label counts to a uniform guarantee

Let $n=f_3(m)<m$. Choose a minimizing instance and a Hall subfamily $S$ with $s=|S|$, $n=t+m-s$, so $s>t$. Removing $N$ if present loses at most one label. The unrestricted bound gives $s-1\le(t/K)^C$. For the restricted bound, [TwoCuts §4](TwoCuts.md) counts labels with three or more middle hits by injecting pairs of five-term progressions. Their number is at most $t^{7/4}/(3\sqrt3)$. Thus we have both
$$
 m-1\le(n/K)^C,\qquad
 m-1\le(n/K_0)^C+n^{7/4}/(3\sqrt3).
$$
Indeed either right side $B$ satisfies $B(u)/u$ increasing for $u>0$. Therefore $B(n)\ge(n/t)B(t)\ge(n/t)(s-1)\ge s-1+n-t=m-1$. The first inequality gives the uniform guarantee. Since $C>7/4$, the second gives the limiting coefficient. The full-rank case $n=m$ satisfies the capped statement and has $n/m^\alpha\to\infty$.

As in [TwoCuts §7](TwoCuts.md), either value of $K$ gives the uncapped criterion
$$
\mathrm{ProjectionBound}(x)\iff
\forall m\ge5,\quad K(m-1)^x\le f_3(m).
$$
By Lemm, $\alpha<\gamma=100/177$. The function $m/(m-1)^\gamma$ increases for $m\ge5$, and the checker verifies $5>2.2728\cdot4^\gamma$. The reverse implication follows from the existing limit $\log f_3(m)/\log m\to\alpha$. These results leave the numerical value of $C$ and the first deficient size open.
