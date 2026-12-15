# Eleven distinct multiples via absent pairs and AP capacity

## Exact statement

For every natural N, finite A contained in {1,...,N}, and real x >= 1,
if |A| <= 11, there are distinct positive integers b(a), one for every
a in A, such that a divides b(a) and

    x < b(a) < x + 3N.

The final declaration is
`Erdos650ElevenPairs.f3_eq_of_le_eleven (m : Nat) (hm : m <= 11)`,
with conclusion `Erdos650Three.f3 m = m`. It uses the existing f3
definition in research/f3-triangles/F3Nine.lean, rather than a surrogate.
The corollary `Erdos650ElevenPairs.f3_eleven` specializes to m=11.

This is the 3N finite variant. The original 2N problem is already settled
by van Doorn, Li and Tang, who treat 2 <= c < 3:
https://arxiv.org/html/2603.28636v1 . This work does not claim a new
solution of that problem, historical priority, or the general 3N result.
Concurrent PR #14 targets the same eleven-element conclusion through
extremal cuts. This packet supplies an independent absent-pair mechanism,
not a second distinct solved target.

The immutable parent is main commit
5dfe738e9acb0ffa156b9777fcf5ef77f38bfa62, containing the certified
ten-case endpoint proof from PR #13. The imported parent namespace is
Erdos650TenEndpoint. No parent theorem is altered.

## Proof mechanism

Write G for the actual multiples neighborhood of a divisor subset S in
the strict integer interval (x,x+3N), and g=|G|. The ten-case theorem
forces any eleven-element Hall obstruction to have exactly |S|=11
and g=10.

The inherited selected-pair construction has globally distinct ordered
pairs. An adjacent pair for label a has gap a. An outer pair has gap 2a
and is allowed only when N<2a. Therefore its gap determines its label.
If P is the selected-pair count, t the exact-three-multiple good count,
r the aligned endpoint exception count, and h the half-endpoint count,

    P + 2t + 4r + h = 5|S|,       r <= 1, h <= 1.

The endpoint a=N is exceptional only when its first multiple is x+N.
An unaligned N supplies three multiples and is included in t.

### Ten coordinates support at most seven distinct-gap APs

DistinctGapTen.lean proves that integer coordinate sets X,Y,Z with
|X|+|Y|+|Z| <= 10 support at most seven AP pairs (u,v), with
u in X, v in Y, 2v-u in Z and distinct differences v-u.

Eight hypothetical pairs force, up to coordinate placement, cardinal
patterns (2,4,4) or (3,3,4), since all three pair projections are
injective. Complete rows and their intersections then force a repeated
difference, or an impossible full rectangle. The seven-pair control
X={0,2,4,6}, Y={10,11}, Z={14,16,18,20} shows sharpness for this
coordinate model. This control is not asserted to be an actual divisor
neighborhood.

It follows that t<=7 when g=10. If r=1, both x+N and x+2N belong to G
and every good triple avoids them. Removing these two actual anchors
leaves eight coordinates; the existing rectangle argument gives t<=5.

### Six missing pairs are forced by a small divisor

Define a universally legal ordered pair u<v to mean that some integer
label d with 0<d<=N divides u, and its gap is d, or its gap is 2d with
N<2d. Every selected pair is universally legal.

If a in S satisfies 2a<N, its first six multiples lie in the interval.
Among their pairs:
- gap 2a forces two missing pairs by parity;
- gap 3a forces two missing pairs modulo 3;
- gap 4a forces one missing pair by parity.

If 3N<=7a, the first-to-sixth gap 5a exceeds 2N, supplying the sixth.
If 7a<3N, a seventh multiple is available; one of two consecutive
gap-5a pairs fails the modulo-5 divisibility condition.

MissingPairs.lean constructs an actual set of exactly six absent pairs
inside the same G. The strict threshold cannot be weakened: N=2, x=1, S={1} has only
three universally illegal pairs. At N=7, x=12, a=3 the seventh multiple
is exactly the excluded right endpoint, so the six-multiple branch is
necessary. It handles both sides of the 3N=7a boundary, without
averaging and without numerical-size restrictions.

### Five mutually selected points are impossible for large divisors

Suppose all labels satisfy N<=2a. Every selected edge has gap at least
N/2 and at most 2N. Five mutually joined increasing points would
therefore have four gaps exactly N/2. Two consecutive gap-N edges then
require N to divide two points separated by N/2, a contradiction.

If there were at most five missing edges on ten vertices, deleting the
lower endpoint of each missing edge would leave at least five mutually
joined points. Thus this case also has at least six missing edges.
No Turan theorem or graph-extremal external premise is needed.

Consequently the exact selected-pair capacity improves from 45 to

    P <= 39 whenever |G|=10.

This unconditional capacity is the central reusable arithmetic theorem.

### Contradiction and final wrapper

For |S|=11 the cost identity is 55=P+2t+4r+h.
If r=0, the right side is at most 39+14+1=54.
If r=1, it is at most 39+10+4+1=54.
Both are impossible.

Every subset of size at most eleven therefore satisfies Hall's
neighborhood condition. The standard finite Hall theorem produces
distinct multiples. The existing floor transport preserves both strict
real endpoints. The final f3 equality follows from this lower bound and
the existing upper bound f3(m)<=m.

## Certification and reproduction

The dedicated exact-head workflow is f3-eleven-pairs.yml. It checks out
and asserts the submitted commit; pins Lean 4.35.0-rc2 and Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55; recompiles all four parent
modules and all four new modules with warnings fatal; checks 32 named
new transitive axiom reports; and rejects source admissions, native
shortcuts, and reachable nonstandard axioms. Permitted axioms are
propext, Classical.choice and Quot.sound.

With that Mathlib checkout prepared and its cache installed:

    F3_ELEVEN_MATHLIB=/absolute/path/to/pinned/mathlib \
      bash research/f3-eleven-pairs/replay.sh

The independent checker runs normally and with Python optimization;
their outputs must agree. Its arithmetic oracle enumerates actual
multiples and tests universal edge legality directly, independently of
Lean's proof representation. Explicit controls cover sharp AP capacity,
six absent pairs, the half threshold, strict endpoints and adjacent
endpoint perturbation.

Certification belongs to the exact source head whose dedicated job
succeeds. A candidate file, an earlier green parent, or a finite scan
does not certify this theorem. The PR description records the successful
job and SHA once obtained. No analytic step is left on paper in the
intended full theorem; until the exact build succeeds its status remains
a complete proof candidate. No merge or external submission is requested.

## Next obligation

This proof establishes only m<=11. It does not establish f3(12), an
asymptotic matching law, or any claim about Erdős #460. At the next
cardinality, both the AP capacity and the absent-pair budget need a
stronger quantitative argument. The exact finite lemmas here can be
reused without importing the full Hall wrapper.
