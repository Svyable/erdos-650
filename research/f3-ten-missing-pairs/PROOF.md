# Ten labels in an open 3N interval: a missing-pair proof

## Exact statement

For every natural N, every A subset of {1,...,N} with at most ten elements,
and every real x>=1, there are distinct natural numbers b_a with
a|b_a and x<b_a<x+3N. Hence f₃(m)=m for every m<=10, using the definition
in the copied F3Nine donor.

This is an independent mechanism, with no priority claim. A mathematical
proof, a finite replay, and a kernel-checked build are different evidence.
The exact commit's CI run is the certification record.

## Work backwards from the obstruction

Put z=floor(x). Every integer in (z,z+3N) lies in (x,x+3N), because its
lower bound is z+1>x and z<=x gives the upper bound. Hall reduces the theorem
to |Γ(S)|>=|S|, where Γ(S) is the set of actual multiples of S in (z,z+3N).

The nine-element donor handles |S|<=9. If a ten-element S failed Hall, its
neighborhood would have exactly nine elements: any nine-element subset
already supplies nine. The Lean assembly instead eliminates sizes0..8
directly with the donor's coarse pair and eight-point bounds.

Write c_a=a(floor(z/a)+1), so z<c_a<=z+a. With index i denoting c_a+ia,
select these increasing index pairs:

| Condition | Pairs |
|---|---|
| a=N | (0,1) |
| 2a<N | (0,1),(1,2),(2,3),(3,4),(4,5) |
| 2a=N | (0,1),(1,2),(2,3),(3,4) |
| N<2a, a<N, c_a+3a>=z+3N | (0,1),(1,2),(0,2) |
| Remaining case | (0,1),(1,2),(0,2),(2,3),(1,3) |

All endpoints lie strictly inside the window. In particular, small labels use
c_a+5a<=z+6a<z+3N, and the half-boundary uses c_a+4a<=z+5N/2<z+3N.

Let t count the fourth row, let r indicate N in S, and let h indicate a
label with 2a=N. The exact number P of selected pairs is

    P = 50 - 2t - 4r - h,       r,h<=1.

Pairs selected by different labels are distinct. Their gap is a, or it is2a
with2a>N. A gap<=N identifies its label as the gap; a gap>N identifies
its label as half the gap. The first endpoint then identifies the index.

A fourth-row label produces a three-term arithmetic progression, one point
strictly inside each third of the interval, with distinct step a. The
distinct-gap donor proves that nine coordinate points support at most six
such progressions. Briefly, seven triples force the three coordinate sets
to have sizes3,3,3 by their three pair-product bounds. One row is full and
another contains two hits. A nonzero translate of the three middle points
then overlaps that set twice, forcing an arithmetic progression and a
repeated step. Thus t<=6, so P>=33; if h=0 then P>=34.

## Six multiples: two parity misses and two modulo-three misses

Every selected pair(u,v) satisfies

    Potential(N,u,v):
      some integer 0<b<=N divides u, and
      v-u=b or (v-u=2b and N<2b).

This uses endpoint divisibility as well as the gap. On (ak,a(k+d)),
writing ak=bT and cancelling a gives dT=k or dT=2k.

A gap3a therefore requires3|k. If2a<N, a gap2a can only use the width-one
label b=2a, since width two would requireN<2a. Hence it requires2|k.

Suppose a<N/2 lies in S. The first six consecutive a-multiples lie in Γ(S).
Among four gap2a pairs, exactly two starting indices are odd. Among three
gap3a pairs, exactly two starts are nonzero modulo3. These give four distinct
nonpotential pairs: two at each gap. They cannot be selected by any label.

Nine neighbors have only36 increasing pairs. Selected pairs and these
four missing pairs occupy disjoint positions in that same set. Thus
P+4<=36, contradicting P>=33. No seventh multiple or gap4/gap5 split is needed.

For arbitrary S containing a<N/2, the same argument gives the reusable bound

    2(P+4) <= g(g-1),         g=|Γ(S)|.

The donor's coarse estimate3|S|<=P+2r and r<=1 then yield

    6|S|+4 <= g(g-1).

This improvement is independent of the ten-element case.

## The complementary case

If all labels are at leastN/2, the nine neighbors' eight adjacent gaps have
sum<3N. At least three are<N/2; otherwise six gaps already sum to at least3N.
These three short pairs cannot be selected.

If h=0, P<=33 contradicts P>=34. If h=1, take a=N/2. The first five
a-multiples lie strictly in the window. Of the two gap3a pairs, at least one
starts at an index nonzero modulo3 and is nonpotential. Its gap3N/2 differs
from all three short gaps. Thus P<=32<33<=P, another contradiction.

Hall's inequality follows for every subset. Its matching gives the theorem.
Injectivity into the m-element label set gives the upper bound f₃(m)<=m.

## Falsifiers and gates

check_gap_mechanism.py uses exact integers for all1<=N<=100,
-10<=z<=3N, and1<=a<=N. It checks the actual slot map and its injectivity,
all four-pair witnesses and half-boundary witnesses. It also compares the
compressed Potential decision to its defining existential on a smaller range.

Its negative controls break the exact hypotheses:

* At N=4, (1,3) is nonpotential but (2,4) is potential: parity matters.
* At N=6, (1,4) is nonpotential but (3,6) is potential: residue modulo3 matters.
* (1,3) is nonpotential at N=2 but potential at N=1: the short-gap assumption matters.
* At N=2,z=0,a=1=N/2, the sixth multiple is6, the excluded endpoint.
* At N=2,z=1, a forbidden width-two slot for a=1 would duplicate (2,4), already selected by a=2.

The workflow compiles all donors and new modules on the same commit, treats
warnings as errors, rejects admissions, and checks the named declarations'
transitive axiom lists against {propext, Classical.choice, Quot.sound}.

## Provenance, duplicates, and licensing

F3Nine.lean is copied without mathematical changes from
Svyable/erdos-650 at9cfa42fd19125487b2ec80f67d4b159d7dd5f68f,
path research/f3/F3Nine.lean.
DistinctGap.lean is the existing main donor at
d977b52b9428138d164adae07980a37262a88adc,
path research/f3-ten-gap/DistinctGap.lean,
blob ea80679cf5d24a4eda6e292f4c6483730eba9c38.
Capacity.lean separately certifies its transport to actual interval multiples.

Concurrent [PR12](https://github.com/Svyable/erdos-650/pull/12), audited at
f2ae3f31f0c596ee79cfad606404ade78f49fcac, uses two-cut saturation.
The branch proof/f3-ten-endpoint-exclusion, audited at
4fa294f8055ab453afadcf769a135ec56cc0bace, uses boundary-anchor exclusion.
Both already claim the same ten-element theorem. Their dedicated jobs were
queued at that audit; their proof status is never transferred to this branch.

The primary paper [arXiv:2603.28636v1](https://arxiv.org/html/2603.28636v1)
treats2<=c<3 and explicitly separates c>=3. Targeted searches found no outside
ten-element3N theorem; this is not certification of historical novelty.

Original files added for this mechanism have the scoped MIT license in
LICENSE.original. No blanket license is applied to the repository, the
copied donors, or its classical2N port.
