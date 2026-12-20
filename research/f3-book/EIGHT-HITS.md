# Eight hits require seven outside marks

Upper and lower bound strategy by Sven Hardy Benson (Svyable). This is an
AI-assisted written proof for the open $3N$ variant. The [previous row
bounds](WINDOW-ANCHOR.md) at `e6088f4` leave $(q,t)=(15,6)$ and $(16,7)$
when an anchor has eight hits. Here we exclude the first case without
search. The argument below is independent of the certificate trees. It
has no Lean verification claim.

**Theorem.** For a positive integer $N$, take $q\le16$ distinct positive integer steps at most $N$
in the open window $(x,x+3N)$ for $x\ge1$. Each step owns all its multiples
in the window. If their union has fewer than $q$ marks and a selected step
$d$ owns eight, then exactly seven marks lie outside $d\mathbb Z$.
Consequently $q=16$ and there are fifteen marks.

Together with `F3Book.window_no_nine`, this bounds every row by **seven**
hits at $q\le15$. The eight-hit case at sixteen labels and the regime
where every row is shorter remain for the structural proof.

## Encode each row by all its available pairs

Call a mark on or off according as it is or is not a multiple of $d$.
Write $t$ for the number off. We have $8+t<q\le16$. Assume $t\le6$.

A row of step $f$ and length $h$ has
$(h-1)f<3N\le(h+1)f$ since its predecessor and successor enclose the
window. Thus $N/3\le d<3N/7$.

Set aside the $C$ rows satisfying either $d\mid2f$ or $h=2$.

* The integer slots $2f/d$ lie between 2 and 6. Slot 1 would have step
  $d/2$, with eight on hits and at least seven intervening off hits.
* The only possible two-hit row is $f=N$ with $x/N$ integral.
  If $d=N/3$, this is already slot 6. If $d>N/3$, slot 6 is unavailable.

Hence $C\le5$. Every other row has at least three hits, and two on hits
must be at least three indices apart. Use **all** pairs of the following
kinds in each such row.

1. Two consecutive off hits, at distance $f$.
2. The ends of three consecutive hits off, on, off, at distance $2f$,
   provided $f>N/2$.

A pair determines the row. A gap at most $N$ gives $f$ directly and a
larger gap gives $2f$. Neither gap is divisible by $d$. Every row under
consideration has a pair. With three hits $f\ge3N/4$, and in any four
hits two consecutive ones must be off.

Let $v$ count equal-residue pairs among the $t$ off marks. Let $p,b$
count rows using exactly one pair, of length three and at least four
respectively. Then

$$
q\le C+\binom t2-v,
\qquad 2(q-C)\le \binom t2-v+p+b.
$$

The first inequality excludes $t\le4$ because $\binom t2\le t+2$ there.
For $t=5,6$, using $q\ge9+t$ in the second gives

$$
p+b\ge
\begin{cases}
7+v & C\le4,\\
5+v & C=5.
\end{cases} \tag{1}
$$

## The three-hit rows

The three hits $L,M,R$ lie respectively in the three **open** bands of
width $N$. Indeed the first is at most $x+f$, the last at least $x+3N-f$,
and equality at a band boundary here would require an aligned $N$-row.
Since $f\le N$, the middle is strictly between the seams.

Each row counted by $p$ has exactly two off hits. Let $l,m,r$ count all
off marks in the three open bands. The bound is

$$
p\le\min(l,r)+\min(m,2l)+\min(m,2r). \tag{2}
$$

* In an $LR$ pair, $L+R$ is a multiple of $2d$. Fixing one endpoint
  fixes the other modulo $2d$, and its allowed spread is at most
  $N/2<2d$ since $3N/4\le f\le N$. These pairs form a matching.
* In an $LM$ pair, $L\equiv2M\pmod d$. Fixing $M$ leaves at most one
  $L$ in an interval of width $N/4<d$. Fixing $L$ leaves at most two
  $M$ since the spread of $2M$ is at most $N/2<2d$. The same reasoning
  applies to $MR$.

For $l+m+r\le6$, (2) gives $p\le6$, improving to $p\le5$ for total
at most five. To see both bounds take $l\le r$. If $l=0$ there are
at most $m$ pairs. If $l=1$, we have at most five for $r=1$ and at
most $3+m$ otherwise. If $l\ge2$, use $l+2m$ and $m\le6-2l$,
or $m\le5-2l$ for the smaller total.

If $p=6$, some $M$ is used in both an $LM$ and an $MR$ pair. Otherwise
$p\le m+\min(l,r)<6$ whenever an outer band is occupied, and $p=0$
otherwise. Likewise $p=5$ forces such reuse when $l+m+r\le5$.
Reuse gives two outer marks congruent to $2M$ modulo $d$, at distance
at least $3N/2$. In particular $v\ge1$ whenever $p=6$.

## The longer rows

For every row counted by $b$, the number $k=3f/d$ is one of $4,5,7$.

* For $f>N/2$, consecutive marks in the off subsequence give exactly
  the charged pairs. Having only one pair forces the four-hit pattern
  on, off, off, on. Indeed five or more hits have at least three off.
  Thus $k$ is an integer at most seven by the anchor span, and
  $k>4$ since $f\ge3N/5$ and $d<3N/7$. Slot 6 would give $d\mid f$.
* For $f\le N/2$ there are at least five hits. Seven consecutive hits
  give at least two off adjacencies. At most two on hits destroy at
  most four of the six adjacencies, and three on hits must be at
  positions 1, 4, 7. For five hits, a single off adjacency requires
  two on hits three apart (at distance four they would leave two off
  adjacencies). For six, both on hits must be interior, at positions
  2 and 5. Hence $k$ is integral with $3<k\le9/2$ since
  $3N/7\le f\le N/2$. This gives $k=4$.

Thus $b\le3$. Two such rows force at least four distinct off marks
of residues $\pm d/3$, giving at least two equal-residue pairs.
Three force six such marks, giving at least six pairs. Here are the
details. Use units of $d/3$ starting at the first on mark. The eight
on marks have coordinates $0,3,\ldots,21$. For $k=7$ the two off marks
are $7,14$. For $k=5$ they are $8,13$ since the first and last hits lie
within $5d/3<2d$ of the window ends, skipping at most one on mark at
each end. The four coordinates $7,8,13,14$ are distinct modulo four.
A $k=4$ row has at least three off marks, all congruent to one another
modulo four in these coordinates, so overlaps at most one of the four.
All these rows contain an on mark, hence the displayed coordinates
are integral and the off marks have the stated two residues.

## Finish

If $C\le4$, (1) is impossible. For $b=0$ use $p\le6$. For $b=1$,
$p=6$ already forces $v\ge1$. For $b=2$ use $v\ge2$, and for $b=3$ use $v\ge6$.

Suppose $C=5$. Then $d<2N/5$ since at equality slot 5 is already $N$
and above equality slot 5 disappears. Slot 3 must be present.
Its step $3d/2$ supplies at least five hits, hence two off marks of
residue $d/2$ at distance $3d<3N/2$. This pair is distinct from every
pair of residues $\pm d/3$ counted above.

If $d=N/3$, eight anchor hits force $x/d$ integral. The row of step
$3d/2$ then supplies at least three off marks. Indeed it has six hits
unless aligned, and in the aligned case $x/(3d/2)$ is even and the
next five indices include three odd ones. Thus $v\ge3$ and $b\le1$
since at most three off marks remain of residues $\pm d/3$.
This contradicts $p+b\ge8$.

If $d>N/3$, the fifth reserved row must be the aligned $N$-row.
At least one seam mark is off, since otherwise $d\mid N$ although
$2<N/d<3$. Thus $l+m+r\le5$ and $p\le5$. If $p=5$, midpoint reuse
forces an equal-residue pair of gap at least $3N/2$, distinct from the
pair of gap $3d$, so $v\ge2$. Now $b=0$ or $1$ contradicts (1).
For $b=2$ we have $v\ge1+2=3$, again impossible. For $b=3$ six off
marks of residues $\pm d/3$ would leave no room for residue $d/2$.
This exhausts all cases. ∎
