# Missing differences and a 17-point obstruction

## A necessary condition for near equality

Write $α=1/C_{3b}$, the limiting open-$3N$ matching exponent.
Take a finite positive law on integer pairs with pairwise distinct differences.
Let $H_D,H_X,H_Y,H_S$ denote the entropies of the difference, first coordinate,
second coordinate and sum, respectively. All logarithms are natural.
Define the balanced deficit by

$$
δ=\max\{(H_X+H_Y)/2,H_S\}-α H_D.
$$

[EntropyGap.lean](EntropyGap.lean) proves $δ≥0$ by taking an independent
copy with coordinates swapped and encoding the two differences in a
common radix. It then proves the following inverse statement
(`heavy_difference`). For a candidate pair $(u,v)$ put
$A=P(X=u), B=P(Y=v), C=P(X+Y=u+v)$.

**If $δ<t≤1$ and**
$$
\min\{(A+t)(B+t),(C+t)^2\}≥e^6 t^{2α},
$$
**then some support point has difference $u-v$.**
The point need not be $(u,v)$ itself. The criterion applies simultaneously
to every candidate. For instance, all differences with
$\min\{AB,C^2\}≥e^6 t^{2α}$ must occur. Using the smoothed version can
also force a difference when one coordinate has zero mass.

To see why, suppose the difference is missing. Insert the point with
unnormalized mass $t$ and renormalize by $1+t$. The old terms in each
projected entropy can only decrease before normalization. The new terms
cost at most $-t\log(A+t)$ and its analogues. The source gains
$-t\log t$ because the difference is new. Restoring normalization costs
at most $4t$ in the doubled inequality since
$2(1+t)\log(1+t)≤4t$. Under the two mass tests, each projected cost
in that inequality is at most $-2α t\log t-6t$ above its old value.
Thus $δ≥t$. The exact intermediate statement `missing_difference`
keeps the three separate logarithms.

There is also an unconditional local gap. If $i$ maximizes the difference
and $j$ has a different sum, `entropy_escape` gives

$$
δ≥\min\{e^{-66}p_i^{11},e^{-6}p_j^2\}.
$$

Use the sum at $j$ and keep whichever coordinate at $i$ makes the
difference increase. The exponent 11 uses $2α-1≥1/11$. The bound
depends on two specified weights, so tiny unrelated atoms need not
weaken the estimate. The argument covers arbitrary nonconstant sums
under the distinct-difference hypothesis.

## Numerical result and transfer

[Seventeen.lean](Seventeen.lean) uses differences $-8,…,8$ and points
$(1+⌊i/2⌋,1+⌊-i/2⌋)$. Only the sums 1 and 2 occur.
The common denominator of the masses is $10^{210}$. To locate the weights
numerically, write $p_i$ for the mass at signed difference $i$, set
$p_{-i}=p_i$, and solve in log coordinates
$\log p_i=a(\log P_X(x_i)+\log P_Y(y_i))+b\log P_S(s_i)$
together with normalization and $H_X=H_S$. Round, correcting the central
mass. The proof only uses the resulting integers. It asserts no optimality
for these weights or support.

The first 158 digits after the decimal point of the certified strict lower
bound are given by the literal rational in
[PathTransfer.lean](PathTransfer.lean), theorem `c3b_seventeen`.
Call that rational $q$. Then $C_{3b}>q$ and

$$
\forall ε>0\quad\exists M\quad\forall m≥M\quad\forall c<4,\qquad
R_c(m)<ε m^{1/q}.
$$

Here $R_c$ is the guaranteed matching rank in an open interval of length
$cN$. The cutoff is uniform even for widths tending to 4 from below.
Use $R_c(m)≤3K(m)≤6f_3(m)$ for $m≥6$ and the logarithmic limit.
The theorem gives an asymptotic obstruction. It does not improve a
finite lower guarantee or establish the same limiting exponent below 3.

## Comparison and scope

* The [catalogue](https://teorth.github.io/optimizationproblems/constants/3b.html)
  lists [Mosaic's 13-point law](https://github.com/teorth/optimizationproblems/pull/92)
  and [Eriksson's upper certificate](https://github.com/lluiseriksson/c3b-katz-tao-world-record/tree/5ac7cf200774f73eb1b28bcb3aa6d605844ab1eb).
  The latter gives $1002539/550576$ with independent replay marked pending.
  A floating-point search adding further Matúš inequalities on the seven-vertex
  coupling reproduced that value. No upper improvement or optimality is claimed.
* The path, symmetrization and single-point perturbation build on the repository's
  [15-point work](ENTROPY_PATH.md) at `969172a`. The differences here are the
  simultaneous marginal test, the two-mass estimate, the extended witness and
  uniform obstruction. The broader entropy method is classical. Historical
  priority for these specific refinements remains unestablished.
* The independent rational interval comparison in [generate_seventeen.py](generate_seventeen.py)
  bounds the improvement over the **actual committed 15-point law** between
  $1.944·10^{-98}$ and $1.945·10^{-98}$. This includes reoptimization and
  increased precision. It does not measure the gain over an optimal 15-point law.
  The Lean proof directly checks the new lower bound using 560-bit log intervals.
  The interval comparison between laws is a separate Python check.

Run `python3 generate_seventeen.py` and `lake build EntropyGap PathTransfer`
from this directory. The generator uses the repository's independent atanh
interval implementation for the comparison and dyadic squaring for Lean input.
