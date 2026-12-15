# An exact weighted test and simultaneous stability for the arithmetic Kakeya exponent

[Lean source](KakeyaDual.lean) · [Earlier single-difference test](ENTROPY_ESCAPE.md)

## One exponent, one weight

Write $α$ for the limiting open-$3N$ matching exponent, so $C_{3b}=1/α$.
Take three subprobabilities $A,B,S$ on the integers. For $b>0$ and
$0≤t≤1$ assign a mass to each pair where all three factors are positive,

$$
Q_{b,t}(u,v)=
(A(u) B(v))^{t/(2b)} S(u+v)^{(1-t)/b}.
$$

Only pairs with positive factors enter the test, including at $t=0,1$.
Lean uses exponentials of logs and requires the budget on every finite
subset. Its interface allows arbitrary unused values subject to that budget.

**Exact criterion.** There exists a single $t$ such that

$$
\sum_{(u,v)\in E} Q_{b,t}(u,v) \le 1
$$

for every choice of references and every finite set $E$ with distinct
differences if and only if $b≤α$. This is a constant-one inequality.
For finite reference supports the strongest test chooses the highest
mass available for each difference and sums these maxima.

* `partition_iff_c3b` identifies the same test at $b=1/c$ with $C_{3b}≤c$.
* `partition_iff_width` identifies it with $(2m-1)^b≤R_{w(m)}(m)$ for
  every $m≥2$, for any sequence $3≤w(m)<4$. Lean states the ratio of logs.
* `universal_weight` and `partition_of_support` give one weight working
  simultaneously for all $0<b≤α$. Its numerical value is unknown here.

### A smaller search for an improved upper bound

[WeightWindow.lean](WeightWindow.lean) uses two rational laws to attack
the weight from opposite sides. For **every** $0<c≤1002539/550576$,

$$
C_{3b}≤c \quad \Longleftrightarrow\quad
\exists t\in(0.6325984,0.8520412)\quad
\text{the mass test holds at }(1/c,t).
$$

This is `WeightWindow.record_iff`. It does not assume the published bound.
At the unknown optimal exponent, `WeightWindow.optimal` guarantees a valid
weight in $(0.61488,0.86634)$ unconditionally.

For each signed difference $i$, use $(1+⌊i/2⌋,1+⌊-i/2⌋)$.
In increasing order of $|i|$, give **each** point the following mass in
millionths, including both signs when $i≠0$.

| Restriction | Numerators |
|---|---|
| Lower on $t$ | 307884, 229840, 94212, 19963, 1969, 74 |
| Upper on $t$ | 785974, 106683, 330 |

The two laws have opposite signs of $U-V$. Each supplies a linear
inequality in $b,t$ via `partition_iff_support`, which proves the entropy
and mass tests equivalent **at the same weight**. Lean checks the dyadic
logarithm enclosures and derives the window with rational arithmetic.

### How the directions meet

For a finite positive law on integer pairs with distinct differences let
$H$ be its source entropy, $U=(H_X+H_Y)/2$ and $V=H_{X+Y}$.
The pairs $(U-αH,V-αH)$, enlarged upwards coordinatewise, are closed under
addition. Indeed, form independent products, choose a radix larger than
the first difference range, and add the second coordinates in that radix.
The difference identifies both atoms, and projected entropies can only
decrease under encoding. No attainable pair has both coordinates negative,
by the balanced entropy inequality.

Each pair restricts the admissible weights $t$ to an interval by
$tU+(1-t)V≥αH$. If a lower endpoint exceeded an upper endpoint, integer
multiples of those two pairs could be added to enter the open negative
quadrant. `common_line` proves this with an explicit floor and a supremum.
In particular the weight is fixed before choosing the alphabet or law.

Normalize the proposed masses by their sum $Z$. Evaluating the weighted
entropy inequality on this law and using cross entropy against the
three references yields $b\log Z≤0$. In reverse, take references constant
$1/r$ on each of three projections of size at most $r$. Select one
representative of every difference. Each has mass $r^{-1/b}$ regardless
of $t$, giving the original counting bound.

## A simultaneous inverse theorem

Use the law's own marginals as references and any valid $b,t$ with $b>0$.
Put $Q=Q_{b,t}$, $δ=tU+(1-t)V-bH$, $R=\exp(-δ/b)$.
Write $e_i$ for the point of mass $p_i$ and choose a replacement $e_i'$
with the same difference. Let $F$ contain one representative for each
of any finite collection of missing differences. All new points must
use positive reference values.

**Theorem** (`replacement_stability`). The three terms share one bound.

$$
\sum_i (\sqrt{Rp_i}-\sqrt{Q(e_i)})^2
+\sum_i [Q(e_i')-Q(e_i)]
+\sum_{f\in F} Q(f) \le 1-R.
$$

Choose the best representative at each old difference, allowing the old
point itself. All three terms are then nonnegative. This controls an
arbitrary number of proposals without a factor for their count.
Keeping every old point gives `joint_stability`.

For the proof, weighted log evaluation gives
$\sum_i p_i\log(Q(e_i)/p_i)=\log R$. Jensen's inequality, implemented
via $\log z≤z-1$, implies $\sum_i\sqrt{Rp_i Q(e_i)}≥R$.
Expand the squares and use the partition bound on the replacements
together with $F$. This proof explains the scaling by $R$.

## Scope and priority

The entropy formulation is classical. See [Green and Ruzsa, §2](https://arxiv.org/pdf/1712.02108).
The entropy to functional inequality step belongs to the general duality
of [Carlen and Cordero-Erausquin](https://webusers.imj-prg.fr/~dario.cordero/Docs/articles/subadd.pdf).
Weighted projection bounds already appear in
[the record literature, Corollary 12](https://arxiv.org/pdf/2611.19594)
and [the 3b catalogue](https://teorth.github.io/optimizationproblems/constants/3b.html).
The separation and affinity arguments use standard tools. The contributions
to evaluate are the exact matching equivalence with a universal weight
and the combined stability statement above. Historical priority is unresolved.

This gives no improved numerical upper bound. The obstacle is now to prove
the partition bound at some $b>550576/1002539$, or to exhibit a witness
ruling out the proposed weights. One failing weight alone cannot exclude
an exponent. Tensor powers of a nonextremal example can have a small
relative deficit but a large absolute deficit. The stability conclusion
is informative for small absolute $δ$.

Run `lake build WeightWindow`. For the axiom reports run `lake env lean -DwarningAsError=true` on each of `KakeyaDual.lean` and `WeightWindow.lean`
in this directory.
