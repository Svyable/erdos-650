# The seven–seven seam: the large-denominator case

Part of **Sven Hardy Benson (Svyable)'s upper/lower-bound pincers** for
the strict open-3N variant. This is a structural lower-bound reduction,
not a new certification of the first-failure theorem in PR #135.

**Proposition.** Suppose a deficient family of at most 16 different
labels contains two seven-hit rows with precisely one common mark. Write
their increasing steps as d=ag, e=bg, with gcd(a,b)=1. Then b≤48.
More specifically, for b>48, the possible numbers of labels with exactly
0, 1, or 2 marks outside the two rows are bounded by 9, 11, and 15.

## The proof

Translate the common mark to 0 and keep the open interval of width 3N.
The two anchor rows give a 13-mark core, represented as (i,0) or (0,j)
via the map (u,v) ↦ ud+ve. Their index ranges contain 0 and have length
seven, so |i|,|j|≤6. We are not asserting that the other rows remain
zero-phase after translation. Write t≤2 for the number of exterior marks.

A row of step f with h hits satisfies 3N≤(h+1)f and (h−1)f<3N.
In particular 3N/8≤d<e<N/2. Call f commensurate if d ∣ 2f or e ∣ 2f.
For each anchor a₀, its slot 2f/a₀ is an integer at most five, and
slot one violates the preceding [short-step reduction](SHORT-STEP.md),
f≥3N/10. There are at most eight commensurate labels altogether.
Any label with at most two hits costs at most one further slot: it
must be N.

**1. Three core hits force commensurability.** The first three core hits
occur within the first five positions; their index span is at most four.
Arithmetic progression interpolation between them gives an identity
Ud+Ve=0, with integer coefficients and |U|,|V|≤48: the sum of the
absolute interpolation weights is at most 8, and the anchor indices have
absolute value at most 6. Since b divides U, b>48 forces U=V=0.
Thus the three lifted points are collinear in the coordinate plane.
Three distinct points on the union of the two axes can be collinear
only on one axis. Two of the three are at row-index distance one or two;
their physical difference then implies the required divisibility.

**2. One exterior mark can feed at most two noncommensurate labels.**
A noncommensurate row with exactly one exterior mark and at least three
hits now has exactly three hits, two of them core. Its core hits lie
on opposite axes, since a same-axis gap would divide f or 2f. Let
the exterior point be y=ud+ve. The three possible extrapolations of y
from core points have first-point weight −1, 1/2, or 2. In each case
u and v are half-integers with absolute value at most 12. Two such
representations of the same y differ, after doubling, by an integral
relation whose two coefficients have absolute value at most 48. Thus
the coordinates (u,v) are unique for these rows when b>48.

For each of the three weights, those coordinates fix the two core points.
Writing X=ud and Y=ve, the corresponding steps are respectively
|A|, |2(A−B)|, and |B|, where A=X+Y/2 and B=X/2+Y. Each eligible
step must lie in [3N/4,N]. If both |A| and |B| lie in that interval,
equal signs give 2|A−B|≤N/2, and opposite signs give 2|A−B|≥3N.
The three weights therefore cannot all occur. This is the signed
two-slot lemma in `SevenSeam.lean` (written with integral coordinates
after clearing denominators).

**3. Together, two exterior marks can feed at most two more
noncommensurate labels.** A noncommensurate row containing both and
having at least three hits has at most four hits by step 1. Their
positive separation must be kf for k=1,2,3 and f∈[3N/5,N].
The k=1 band is disjoint from the k=2 and k=3 bands, so a fixed
separation permits at most two distinct steps.

The totals, including the commensurate and two-hit slots, are
8+1=9, 8+1+2=11, and 8+1+4+2=15. Deficiency with 13+t marks
requires at least 14+t labels. That is impossible in each case.

## Exact boundary of this reduction

For two seven-hit rows the prior [pair cap](TWO-ANCHOR.md) forces
precisely one common mark: the lower bound on their union is 13.
This note reduces that shape to the 176 coprime pairs
`1 ≤ a < b ≤ 48` with `3b < 4a`. These ratios are candidates
for an exact replay, not assertions of realizability. The proof above
does not cover those ratios, or families with no such anchor pair.
The signed arithmetic core is separate from the written row geometry.
