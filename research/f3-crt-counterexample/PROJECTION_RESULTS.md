# Finite matching and the real sum–difference constant

Let $\alpha$ be the limit of $\log f_3(m)/\log m$ for strict open windows
of length $3N$. For a finite set $G$ of integer pairs write $X,Y,S,D$ for
the sets of first coordinates, second coordinates, sums and differences.
Put $d=|D|$ and $r=\max(|X|,|Y|,|S|)$.
See [the single-distribution criterion](MASS_POWER.md) for an equivalent
energy inequality at competitive exponents and a sufficient square test.


## The endpoint and its finite gap

[Constant3b.lean](Constant3b.lean) checks both numerical targets of
[Formal Conjectures PR 9087](https://github.com/google-deepmind/formal-conjectures/pull/9087)
against its local definitions at commit
`133f6ae865ed8f2f4d6ee049aa8edc55d5b2e9bf`. The file proves that the
infimum defining the real constant $C_{3b}$ is $1/\alpha$. It deals
with empty and singleton outputs and excludes nonpositive admissible
exponents. The exact numerical value is open here.

For every $d\ge2$, [Nonattainment.lean](Nonattainment.lean) proves

$$
\log r-\alpha\log d\ \ge\ \frac{\log 2}{11(4d^6-1)}.
$$

The bound holds for every torsion-free abelian group.
[ProjectionTransfer.lean](ProjectionTransfer.lean) models all four
finite cardinalities exactly over the integers. It separates finitely
many nonzero differences by an integer homomorphism on a finitely
generated subgroup. In the reverse direction, one infinite-order
element suffices. For real pairs [StrictConstant.lean](StrictConstant.lean)
gives the strict inequality $d<r^{C_{3b}}$ in the original normalization,
also for larger ambient sets of first and second coordinates.

### Why equality is impossible

1. If $r\ge d$, the earlier $\alpha<3/5$ suffices. Otherwise more than
   one sum occurs. Let $x=\max X$ and $y=\min Y$. Choose a sum $s\ne x+y$.
   If $s<x+y$, the pair $(x,s-x)$ has a difference above the previous
   maximum. If $s>x+y$, swap the coordinates and use $(y,s-y)$.
   In either case one can add a new difference while keeping the first
   coordinates and sums unchanged. See [Fresh.lean](Fresh.lean).
2. In $N$ positions allow exactly one occurrence of that extra pair.
   Its position is recovered from the difference word. There are
   $Nd^{N-1}$ differences, at most $r^N$ first-coordinate words and
   sum words, and at most $Nr^{N-1}$ second-coordinate words.
3. Take the product with the transposed construction. When $N\ge r$
   this gives $N^2d^{2N-2}$ differences at cost at most $Nr^{2N-1}$
   in every projection. A sufficiently large radix retains all distinct
   difference words in the integers. [DefectPower.lean](DefectPower.lean)
   constructs the products and proves the exact count.
4. Apply the optimal projection bound. Rearranging gives
   $(2N-1)(\log r-\alpha\log d)\ge(2\alpha-1)\log N-\alpha\log d$.
   At $N=2d^6$, the coefficient of $\log d$ on the right is
   $11\alpha-6\ge0$ by Katz–Tao. What remains is at least $\log(2)/11$.

## Consequences for matching

[StrictMatching.lean](StrictMatching.lean) proves the same logarithmic gap
with $d=2m-1$ and $r=f_3(m)$ for $m\ge2$. For progression kits the
corresponding pair is $d=2n+1$, $r=K(n)$ for $n\ge1$.
Thus no finite subfamily of these matching inequalities suffices to determine the optimal exponent.

`Constant3b.uniform_cutoff` gives the stronger statement with varying
width. For any cutoff $M$, there exists a single $x>\alpha$ passing the
tests $(2m-1)^x\le R_c(m)$ at every $2\le m\le M$ and every multiplier
$c\ge3$. There is a single threshold $L>M$ such that
for **every** $m\ge L$ and **every** $3\le c<4$ we have
$R_c(m)<(2m-1)^x$. In fact `eventual_failure` proves the latter
conclusion for any $x>\alpha$, using $R_c(m)\le 6 f_3(m)$ uniformly.
The first size where perfect matching fails remains a separate question.

## A rational lower certificate for the real constant

`Constant3b.c3b_fifteen` proves in Lean

$$
C_{3b}>
1.77898884142069354980519388747728947511000857746831035126181630976374130109562518065864398249347.
$$

The construction adds the two outside differences to the path of
[Mosaic Intelligence](https://github.com/teorth/optimizationproblems/pull/92).
[Lin's remark](https://github.com/teorth/optimizationproblems/pull/185)
describes the earlier reoptimization on thirteen points. See
[ENTROPY_PATH.md](ENTROPY_PATH.md) for the **separate** written
nonattainment proof for probability laws and the exact rational comparison
against a local region of thirteen-point laws. The comparison is local
and is checked by Python. The displayed lower bound itself is fully
formalized and does not depend on the Python checker.

For any finite, strictly positive law on integer pairs with distinct differences,
[Entropy.lean](Entropy.lean) proves
$\alpha H(X-Y)\le\max(H(X),H(Y),H(X+Y))$ using finite sums.
[IID.lean](IID.lean) and [Typical.lean](Typical.lean) give a common set
of words of probability at least one half by bounding the sum of four
squared deviations. Product probabilities bound the word count below
and the three projected counts above. [TensorProjection.lean](TensorProjection.lean)
transfers to scalar integers. Taking arbitrarily long words eliminates
the fixed loss of $\log 2$. This is the usual entropy formulation of the
sum–difference problem, proved here in the case needed for the example.

[LogBound.lean](LogBound.lean) checks fixed-point squaring inequalities
for 400-bit logarithm bounds. [EntropyCertificate.lean](EntropyCertificate.lean)
aggregates them with integer weights. [Fifteen.lean](Fifteen.lean) verifies
the weights, injection, projected masses and strict rational comparison
by kernel reduction. The generation scripts supply candidate inputs only.

## Reproduction

Use the pinned Lean 4.33.1 and Mathlib package in this directory.
Run `lake build StrictConstant` and `lake env lean -DwarningAsError=true StrictConstant.lean`.
To regenerate the data, run `python3 generate_fifteen.py` and compare
`Fifteen.lean` with the committed file. Run `python3 -I verify_path.py`
for the independent interval calculation. The implementation is
AI-assisted. No priority claim or unrestricted conjecture closure is made.

See [Missing differences and a 17-point obstruction](ENTROPY_ESCAPE.md) for the subsequent inverse theorem, quantitative entropy gap and uniform matching consequence.

[Exact weighted test and simultaneous stability](KAKEYA_DUAL.md) proves an equivalent partition inequality and one bound on all missing differences and representative changes.
