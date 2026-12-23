# Equal-hit common rank and the three six-row obstruction

Scope: open real 3N window, distinct positive steps bounded by N, independently phased progressions (the existing integer common-origin instance is a specialization). No claim of full closure, no claim of novelty or source-only Lean replay.

## Book spine

For two distinct steps d<e with exactly n hits in the same open interval, any common mark has the same ordinal index in both rows. Starting from the common mark and stepping left, the shorter row must have at least as many preceding hits; stepping right yields the same inequality on following hits. With equal total n, both inequalities are equalities. Consequently two equal-hit rows meet at most once.

Suppose three six-hit rows belong to a deficient family of at most 16 steps. Their union is at least 15 marks. To have deficiency, it must be exactly 15, the family must have 16 steps, and all three pair intersections must be distinct. There are no other marks. In order of increasing steps d<e<f, write the ranks of the pair intersections as i for (d,e), j for (d,f), k for (e,f). Each shared rank is identical within both rows. Subtracting the three intersection equations gives
```
(j-i)(e-d) = (k-j)(f-e).
```
After reflection choose i<k, so i<j<k. Thus the only ordinal shapes are the 20 three-element subsets of six ranks. Lean formalizes the rank and cycle identities in CommonRank.lean, with the finite shape count.

Normalize d=1 and translate the (d,e) intersection to zero. Let z=e/d, h=j-i, k0=k-i, l=k-j. Then f/d=(k0*z-h)/l. Six hits on the shortest row force window length ≤7; the longest row's five intervals fit strictly, so 1<z<f/d<7/5. All 15 marks are affine forms in z with small integer coefficients after multiplying by l.

Any selected step strictly below N contributes a three-term progression of marks in the open window. Step N contributes at most one additional candidate and may be aligned. The distinct-step budget is therefore controlled by the number of distinct positive three-AP gaps.

## Exact computation, not a Lean theorem of full exclusion

For each of the 20 symbolic shapes, each ordered midpoint equation is either identically zero (a symbolic three-AP) or fixes a single rational ratio. In the generic case, there are at most eight symbolic gaps. At a rational root, reject ratios outside the step order, coincident extra marks and windows incapable of containing the marks while excluding each row's immediate neighbors. Every remaining actual step is at most one third of the maximum feasible window length. The exhaustive exact rational sweep in check_three_six.js finds 188 shape/root pairs, 118 passing the necessary window tests, and at most ten distinct candidate positive gaps. Adding N gives ≤11, contradicting the required 16.

The checker is independent of any bound on N or the phase; small integer coefficients are exactly represented in JavaScript. The positive control N=16, x=35, steps 7,8,9 has 15 marks, so a union-cardinality argument alone cannot rule out this case.

**Remaining Lean seam:** certify the finite affine sweep and connect it to the existing Window interface. The equal-rank lemma is a reusable arithmetic bridge; this draft does not change #174 or claim that the ≤6-hit regime is closed. Zero, one or two six-hit rows remain.
