# Joint residue budget and independent construction attack

Scope: strict open-3N free variant of Erdős #650, not the original solved 2N
problem. No global threshold claim, priority claim, Palomar or FC action.
Independent branch; no proof status inherited.

## Uniform lower-side theorem (written proof)

Take any inclusion-minimal deficient family of q distinct positive
integer labels <=N. Its exact neighborhood G has q-1 marks. Choose its
SMALLEST label a; its menu has M marks. Let T be the other t=q-1-M marks,
all nonzero modulo a. Write h for the number of members of T with
a|2z, i.e. the unique nonzero self-opposite residue class if it exists.

The window has length 3N<= (M+1)*a. Classify each nonexceptional label b
using a consecutive triple of multiples. If a|2b, write 2b=k*a;
since b>=a and b<=N, 2<=k<=floor(2(M+1)/3). Distinct labels have
distinct k. If h=0, any such k must be even: an odd k has a nonintegral
half-anchor gap, and among any two consecutive b-multiples at least one
is nonzero modulo a but zero after doubling. Even k correspond to
positive b/a<=floor((M+1)/3). Thus the commensurate count is at most
C(M,h)=(M+1)/3 if h=0, or floor(2(M+1)/3)-1 if h>0 (first quotient floored).

Otherwise a does not divide 2b. At most one mark of the triple is
on the anchor. If an adjacent pair lies off the anchor, charge b to
that unordered pair (full difference); otherwise charge to the two
outer off-anchor marks with on-anchor midpoint (half difference).
Distinct labels within each charge type cannot use the same pair.
Allow one extra label for the aligned exceptional N with two marks;
no attempt to force that exception into either pair class.

Partition non-self-opposite off-anchor marks into opposite-residue
orbits {r,-r}, allowing one empty class. For an orbit with p and s
marks on the two sides, half-difference pairs number at most p*s.
Full-difference pairs are forbidden within any single residue class
and within the h self-opposite marks: if two marks have equal residue,
their difference is divisible by a, and if both are self-opposite,
twice their difference is divisible by a. Half-difference pairs are
forbidden at a self-opposite mark, since a|(u+v) and a|2u imply
a|(v-u), contrary to noncommensurability. Therefore

    F + H <= binom(t,2) - binom(h,2)
             + sum_orbits [p*s-binom(p,2)-binom(s,2)]
          <= binom(t,2) - binom(h,2) + floor((t-h)/2).

The last step follows by expanding (p-s)^2>=0 and summing.
This jointly accounts for lost full-pair capacity, unlike the
separate Mantel estimate from #56. It permits an edge to be used
in both classes when legal: no unjustified disjointness assumption.

Consequently q<=C(M,h)+binom(t,2)-binom(h,2)+floor((t-h)/2)+1.
For q=14,15,16, t<=4 and h<=t, the finite arithmetic contradicts q.
Hence the *smallest-label menu* has M<=q-6, giving

    a_min >= 3N/(q-5).

This also covers aligned windows because of the extra +1. For real
origins, the strict floor-origin integer window is contained in the
original window; a Hall failure persists in that contained window.
For a first failing size, all proper subsets are still matchable,
so its mark count is q-1. The bound on a_min applies to that witness.
Do not claim every label has at most q-6 marks; only the minimum-label
menu does. Other labels may have one additional mark.

The t=4 capacities (including the aligned +1) by h=0,...,4 are:
14: [12,13,12,9,6], 15: [12,14,13,10,7], 16: [13,15,14,11,8].
At t=5 and q=16 the caps are [16,19,17,15,11,7]: only h<=2 remains,
and in a regular (no exception) window h=0 is also excluded.
For q=15, t=5 only h<=2 remains with or without alignment.
For q=14, t=5 aligned h=3 still survives, regular h=3 is excluded.
These are exact arithmetic, not assertions that surviving cases exist.

ResidueBudget.lean formalizes the group algebra, finite sum inequality,
divisibility steps, quotient-index restriction and small-capacity
arithmetic endpoint. The residue-orbit partition, label-to-pair injection,
and actual-window adapter are still written mathematics. Full new Lean
certification is pending at creation. residue_check.py ran in Python
normal and -O: 376739 finite residue-multiset controls and a sharp K2,2
half-edge control. These controls are independent sanity checks, not
the proof of the universal group inequality.

## Upper side: new independent tight-window basin

PR59's genuine 15/15 control at N=421 and origin
110796530642924944117119659579566385 provides a different geometry
from the Lemm 17/16 construction. For 401<=N<=441 and -2000<=shift<=2000,
construct an injective legal matching for ALL labels 1..N at the
exact integer origin plus shift. Each assigned offset is checked
against the strict endpoints and the exact modular remainder.
All 164041 windows passed locally. Thus every label subset of every
tested window is matchable. This is a bounded result, not a universal
statement about other origins or scales.

## Upper side: complete one-mark geometry repair

For each proposed set of 15 marks, enumerate every pair straddling
the first cut, with gap a<=N. Every actual label has such a pair
(including aligned N), and its full menu is recovered by stepping
both directions until the strict endpoints. Record distinct possible
gaps whose ENTIRE progression lies in the proposed set. Multiple phases
of a gap are allowed. If at least 16 distinct gaps are possible, the
code also attempts an exact pairwise-compatible generalized CRT choice.
The checked region:
- N=421, all 15-mark sets at replacement distance <=1 from the tight
  PR59 control: 18706 distinct sets, maximum 15 gaps.
- N=1811, all 15-mark sets obtained from the Lemm witness's 16 marks by
  deleting one, or deleting two and inserting one new mark: 649936 sets,
  maximum 15 gaps. Data attributed to Lemm arXiv:1404.3745v2 and PR47.

The complete local C++ run found no configuration with 16 gaps,
even before CRT. No solver assumptions. At most 15 marks are possible
in these fixed-size sets; any smaller union in the same region can
be padded to 15 marks and would still be covered if the padded set
belongs to the declared repair family. Do not broaden that scope.
Total 668642 distinct 15-mark sets, with four 15-gap sets in each
region. This supersedes a random repair trial only in those regions.

## Residual

Anchor-normalized QF_LRA experiments at t=5 for q=14,15,16, each with
and without the aligned exception, returned UNKNOWN after 12s limits.
No new solver exclusion. The next exact bridge is to charge t=5
joint residue capacity against the full progression phase and
first-failure sliding constraints; combine with the six unresolved
16-label symmetry cases in PR59. Keep the global obstruction search
independent. The new minimum-label bound is unconditional as a written
argument, not yet an unconditional Lean proof of f3(16)=16.
