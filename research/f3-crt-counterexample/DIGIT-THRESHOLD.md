# Exact threshold 17 in the three-pool digit model

**Scope: written reduction + exhaustive exact rational computation, not
an unconditional Lean proof of the general f3 threshold.** The smallest
cardinality of a finite P of integer pairs (w,v) with injective code
2w+v and |pr_w P|+|pr_v P|+|pr_(w+v) P| < |P| is 17. In fact the
lower bound holds for real coordinates. The upper witness is the
already certified P17, not new.

## Complete reduction

The chain capacity inequality and its permutation variants in CHAIN.md
exclude every positive size below 14 and reduce sizes 14--16 to the
eight (size, sorted profile) cases below. These are bounds on actual
projection sizes, not on the magnitudes of coordinates. One may take
the projections to be exactly the used pools, so every dependent rank
is used.

Project the pairs onto the two smallest pools, order both axes
increasingly (negate a difference axis when necessary), and sort the
third pool. Every selected grid cell receives the rank of x_i+y_j in
the dependent pool. The rank assignment is strictly increasing on
comparable distinct selected cells. The code, up to an overall sign,
has one of the three forms 2x_i+y_j, x_i+2y_j, x_i-y_j. Indeed W,V
gives the first two forms; W,S uses -W and S with code W+S; V,S
uses -V and S with code 2S-V. Swapping axes just swaps coefficients.

Enumerate every word of selected/absent cells with m selected and c
distinct ranks. In row-major order the frontier entry for a column is
the maximum rank of the northwest rectangle already processed. The
next predecessor maximum is the maximum of the old entry for this
column and the newly updated entry immediately to the left. The cell
is absent or has any rank strictly greater than that maximum.
The count recurrence exhausts those disjoint choices and prunes only
impossible remaining cardinalities. The enumeration follows precisely
the transitions with positive full-rank completion count. The checker
also verifies each output word directly against every comparable pair
and rejects duplicates. This is independent of coordinate size.

For each word form rational equations x_i+y_j=x_k+y_l whenever the
two selected cells have the same rank. Reduce exact coefficient vectors
by Gaussian elimination over Fraction. A required strictly positive
adjacent-axis or adjacent-rank increment reducing to zero rules out
the pattern. Otherwise, for every possible code orientation, two
distinct selected cells have equal reduced code rows: their difference
is in the span of the equality equations and the codes must coincide.
No numerical tolerance, LP solver, probabilistic search, or bound on
integer coordinates is used.

| size | profile | all rank patterns | all ranks used | zero order | collision all orientations |
|---:|---|---:|---:|---:|---:|
|14|4,4,5|1|1|0|1|
|15|4,4,6|2|2|0|2|
|15|4,5,5|66|66|22|44|
|16|3,6,6|1|1|0|1|
|16|4,4,7|1|1|0|1|
|16|4,5,5|2|2|0|2|
|16|4,5,6|965|953|613|340|
|16|5,5,5|10424|10414|7300|3114|

The P17 control has 17 distinct codes and pool budget 16. Therefore
the exact digit-model threshold is 17. The separate row-subset / rank
enumeration local experiment agrees with the frontier counts; for
5x5 it exhausted C(25,16)=2,042,975 subsets and found 3,418 with
admissible ranks. The checked-in frontier script is a standalone
standard-library replay, including Python -O, of the full result.

## Certification boundary and next theorem

LinearCertificate.lean proves the general linear-combination / collision
soundness implications (kernel check pending at creation). It does not
yet reflect the full enumeration or the chain capacity/coordinate
adapter into Lean. The exact numeric certificate is computational.
No upstream claim or Palomar registration. The previous bounded search
is superseded for this particular model, not for arbitrary windows.

**Flip:** show any inclusion-minimal Hall-deficient family of <=16
actual labels in an open 3N window yields this regular three-pool
structure with injective codes, or give a complete separate exclusion
of nonregular histories (extra multiples, a mark shared across layers,
and endpoint boundary cases). Without that bridge, even f3(14)=14
does not follow from the digit theorem.
