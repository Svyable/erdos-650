# Commensurate phase cuts: repair the rank-to-arithmetic gap

**Written unconditional bridge; Lean certification pending.** Base
3acb8b6f055d35bfe391f93efc6a95daa966e903. No f3(14..16) theorem or
priority claim. This is a complementary attack on #62's six unresolved
sixteen-label cases, not another histogram filter or a duplicate of the
smallest-stride anchor lane.

Let absolute origin be k, two first-band offsets 0<x<y≤N, and positive
strides a,b with a|(k+x), b|(k+y). If r*a=s*b for positive integers r,s,
then a|s*(y-x), simply subtract the two multiples after multiplying by s.
Write s*(y-x)=j*a. If a complete window of length 3N has fewer than q
marks then 3N≤q*a: otherwise q consecutive multiples of a after k all
lie strictly inside. Since y-x<N, multiplying by 3 gives
**0<3j<qs**. Therefore every selected edge pair at ratio s/r satisfies
a finite linear disjunction, with j in {1,...,floor((qs−1)/3)}.

The new Lean file states and attempts the complete actual-window adapter
from the finite set of marks, rather than assuming the spacing bound.
There is no assumption that a Hall witness is minimal. Both regular and
aligned geometries are covered by the same arithmetic implication.

The external solver extension adds this exact phase implication to
#62's first-cut edge family for reduced ratios up to a configurable
limit. Same-row/same-column pairs need no extra cut; sharing a multiple
already synchronizes them. The finite ratio list is a **necessary
filter**, not the full arithmetic criterion and not sufficient to
exclude any of the residual profiles.

For a *fixed rational* full-menu model, multiply by a common denominator
to make N, offsets and strides integral. A common origin exists exactly
when each pair of anchor residues agrees modulo gcd(a,b) (generalized
CRT). The constructive Python checker merges the congruences and
reconstructs every actual multiple; adding a common period makes the
origin positive. This is a written/classical CRT bridge plus an exact
algorithm, not a Lean proof of generalized CRT. A rank SAT receipt
without this check is not an actual counterexample. One failed rational
model is not an exclusion of its entire rank case.

Controls: the 17-label Lemm inventory used in #62 has exactly 17
distinct first-cut labels, passes all pair congruences, and the
constructed origin has exactly the original 16 marks. In contrast,
the independently phased complete menus a=4, x=1 and b=6, y=2 at N=6
cannot have a common origin (2 does not divide 1). The weak endpoint
bound is sharp at N=a, k=0: the two interior multiples give q=3.
The positive/negative-origin pair replay tests the bounded index
independently of the Lean proof. The new solver's fixed 17 control must
be SAT; no new UNSAT receipt is asserted.

Reproduce:
    python3 research/f3-commensurate-phase/phase.py --replay
    python3 -O research/f3-commensurate-phase/phase.py --replay
    python3 research/f3-commensurate-phase/phase.py 16 5 5 5 0 --flags 0 0 --timeout 90000

No external submission. Exact-head warning-as-error Lean, five named
transitive axiom audits, and both replay modes are required. Local
Lean unavailable at authoring; do not promote proof status on code alone.
