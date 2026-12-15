# A coefficient above 5/2 at the exact exponent

**Written proof.** Let $C$ be the optimal sum–difference exponent of
[Two cuts and a midpoint](TwoCuts.md), §6, and $\alpha=1/C$. In the strict
open $3N$ problem, write $n=f_3(m)$. If $n<m$, then

$$
 m-1\le (n/2.5039)^C+\tfrac12 n^{7/4}.
$$

Consequently $\liminf_{m\to\infty} f_3(m)/m^\alpha\ge 2.5039$.
The error term means that this coefficient need not hold at every finite size.
The same argument with the classical Katz–Tao weights gives
$m-1\le (n/2.6282)^{11/6}+\tfrac12 n^{7/4}$ when $n<m$.
The [integer checks](check_four.py) cover the numerical comparisons.
The mathematical argument has not been formalized.

## The entropy weights

By the type and separation arguments of [Two cuts and a midpoint](TwoCuts.md),
§§1 and 6, there are fixed weights $v,c$ with $c=1-2v$ such that
for all finitely supported integer pairs,

$$
 \alpha H(X-Y)\le vH(X)+vH(Y)+cH(X+Y).
$$

Use natural logarithms. Taking $Y=-X$ gives $v\ge\alpha/2\ge3/11$.
For the other end, give $(1,0),(0,1),(0,0)$ respective masses $.09,.09,.82$.
Write $h=H(.09,.91)$, $s=H(.18,.82)$ and $d_*=H(.09,.09,.82)$.
Then $(6/11)d_*\le 2vh+(1-2v)s$. The right side decreases with $v$
since $h<s$. At $v=155/358$ it is strictly less than $(6/11)d_*$, so

$$
 3/11\le v<155/358.
$$

For the comparison one can exponentiate after clearing denominators,
using $\exp(M H(n_i/M))=M^M/\prod_i n_i^{n_i}$ for $M=\sum_i n_i$.

## Geometry when there are at most four hits

Take a Hall subset $S$ with union of menus $T$, and write $t=|T|$.
Set aside the possible label $N$ and all labels with at least five hits.
There remain $g$ labels, each with three or four hits.
For geometry alone normalize positions by $p\mapsto(p-x)/N$ and write
$d$ for the normalized step, so $0<d<1$. All entropy variables below
use the actual integer positions.

Every remaining label has a hit in $M=(1,2]$. The predecessor and successor
of any such hit lie strictly inside $(0,3)$. Thus there are one or two
hits in $M$. In the outer intervals $L=(0,1]$ and $R=(2,3)$, call a point
**far** if its distance from the nearer endpoint of $(0,3)$ is at most $2/3$,
and **inner** otherwise. The two edges of $M$ are $(1,4/3]$ and $[5/3,2]$.
The remaining part of $M$ is the center.

* With two middle hits, the four hits are $l,1+a,2-b,r$, where
  $a>0$, $b\ge0$, and $a+b=1-d$. Both outer marks are far.
  Indeed $l=2a+b$ and $3-r=a+2b$ are at most $2(1-d)$, and also
  at most $d$ since a fifth hit is absent. The minimum of $2(1-d)$
  and $d$ is at most $2/3$. It follows that $a,b\le1/3$, so the
  two middle hits lie on opposite edges.
* With one middle hit on an edge, at least one of its two immediate
  neighbors is inner. For a hit $z\le4/3$ the right neighbor satisfies
  $2<z+d<7/3$. For $z\ge5/3$ the left neighbor satisfies $2/3<z-d\le1$.
  This also covers a possible fourth hit on an outer side.

## A weighted count

Assume $g>0$. Choose a label uniformly and independently choose a fair sign.
For the positive sign take the first middle hit $Z$ and set $X,Y$ to its
predecessor and successor. For the negative sign take the last middle hit
and reverse the neighbor order. For each sign, $X-Y$ is uniform on $g$
distinct values and $X+Y=2Z$. Thus $\alpha\log g$ is bounded by the
sign average of $vH(X)+vH(Y)+cH(Z)$, with each entropy taken at fixed sign.
That average is affine in $v$, so we may bound it separately at both
endpoints even though the original entropy inequality need hold only for
the actual $v$.

Fix an endpoint and numbers $0<A<1$, $B,D>0$, $B+D<1$. For a positive
sign the designated outer side and designated middle edge are the left ones.
For a negative sign they are the right ones. Give the three variables the
following weights on $T$, with unlisted weights zero.

| Position | $w_X$ | $w_Y$ | $w_Z$ |
|---|---|---|---|
| Designated far | $x_F=2A/v$ | 0 | 0 |
| Opposite far | 0 | $y_F=2(1-A)/v$ | 0 |
| Designated inner | $i=1/v$ | 0 | 0 |
| Opposite inner | 0 | $i$ | 0 |
| Designated middle edge | 0 | 0 | $h_0=2D/c$ |
| Opposite middle edge | 0 | $w=2B/v$ | $j=2(1-B-D)/c$ |
| Center | 0 | 0 | $z_0=1/c$ |

At each mark the sign average of $v w_X+v w_Y+c w_Z$ is one.
Every variable has positive weight at each of its possible values.
For a variable $U$ and a weight $w_U$ at a fixed sign, relative entropy gives

$$
 H(U)\le \log\sum_{p\in T}w_U(p)-\mathbb E\log w_U(U).
$$

Average the three bounds with weights $v,v,c$ and average over the signs.
By concavity of the logarithm the first terms contribute at most $\log t$.
For the subtracted terms, exponentiate their sign average separately for
each label. Since $x_F y_F\le i^2$, the geometry gives the lower bounds

| Type | Lower bound |
|---|---|
| Two middle hits | $(x_F w)^v h_0^c$ |
| One middle hit on an edge | $(x_F y_F i^2)^{v/2}(h_0 j)^{c/2}$ |
| One middle hit in the center | $(x_F y_F)^v z_0^c$ |

In the second row a fixed outer mark plays both endpoint roles across
the two signs. An inner mark contributes $i^2$ in place of $x_F y_F$.

All three expressions exceed $K$ in each row below. All decimals are
rational, and raising to twice the denominator of $v$ suffices to check
these comparisons by integer arithmetic.

| $v$ | $A$ | $B$ | $D$ | $K$ |
|---|---|---|---|---|
| $3/11$ | .682799 | .179897 | .559966 | 2.5039 |
| $155/358$ | .597398 | .386134 | .366722 | 2.5039 |
| $4/11$ | .652095 | .288553 | .463931 | 2.6282 |

The first two rows prove $\alpha\log g\le\log(t/2.5039)$.
The last row uses the classical inequality with $\alpha=6/11$ and
$v=4/11$ directly. The corresponding count bounds are automatic if $g=0$.

## Restoring longer menus

If $r$ labels have at least five hits, take five consecutive hits per
label in both directions. These $2r$ signed steps are distinct.
The five-term count of [Two cuts and a midpoint](TwoCuts.md), §4,
uses only the distinct signed steps and support bounds on the five
positions. Here every position is in $T$, hence $(2r)^4\le t^7$.
Therefore $|S|-1\le(t/2.5039)^C+t^{7/4}/2$. The Hall argument in §5
applies unchanged since the right side divided by $t$ increases for $t>0$.
Finally $C>7/4$ makes the error lower order. The classical version
follows in the same way.

## A smaller error term by centering the block

The five-term count can keep the two halves of the whole window separate.
For each discarded label with at least five hits, choose a hit closest to
$3/2$ in normalized coordinates, breaking ties toward the left. This
point has two hits on either side. Indeed a nearest hit lies within
$d/2$ of $3/2$. When $d<3/5$, even its second neighbors lie at distance
at most $5d/2<3/2$ from the center. When $d\ge3/5$, there are exactly five
hits and the middle one is within strict distance $(3-4d)/2\le d/2$ of
$3/2$. This proves the claim in both cases.

Let $L_0,R_0$ be the mark counts strictly to the left and right of
the center. In each chosen increasing progression the first two positions
are strictly left of the center and the last two strictly right. The
five-term injection from [TwoCuts §4](TwoCuts.md) bounds the fourth
power of the progression count by the product of the five support sizes
with exponents $(2,2,1,1,1)$. Applying it first to the $r$ increasing
progressions and then to their reversals gives
$$
r^4\le L_0^4 t R_0^2,\qquad r^4\le R_0^4 t L_0^2.
$$
Thus $r^4\le (L_0R_0)^3t\le t^7/64$. With $n=f_3(m)<m$ the same Hall
argument gives the stronger finite estimate
$$
\boxed{m-1\le (n/2.5039)^C+\frac{n^{7/4}}{2\sqrt{2}}.}
$$
The replacement of the error term also applies at the classical weights.
