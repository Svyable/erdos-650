# Output-labelled collision graph for full three-column AP rectangles

Parent #17 a3caf0bb76ec4dba8813a83286700ab7b1ec87bf, importing its
unchanged #16 DistinctGapTen. This is an unconditional finite theorem,
not f3(12), not a new solution of the original 2N problem.

During this round an independent local proof of the eleven-coordinate
eight-AP bound and its actual regular pair-wall adapter compiled. A
fresh duplicate search found concurrent #20 and #25 proving the same
cap with closely related mechanisms. We intentionally do NOT land a
third copy of that proof. The distinct reusable formulation here is
the exact collision accounting for arbitrarily many full rows, not a
new claim of the eight-AP result. The overlap lemma reuses
Erdos650.ten_two_hits_repeat (parent #16).

## Definitions

Let X,Y be finite integer sets with |Y|=3 and the entire X x Y
rectangle have distinct signed gaps y-x. rightCoords is the actual
image z=2y-x. rowsAt(z) is the set of x such that z appears in that
row. Every fibre has size at most three. Distinct rows overlap in
at most one output coordinate, using the parent arithmetic lemma.
collisionEdges is the union of ordered off-diagonal row pairs in
each output fibre. Those edge inventories are pairwise disjoint
across outputs. tripleCoords retains the outputs shared by three
rows.

The edge adjacency is precisely a,b in X, a != b, and
a-b = 2(u-v) for some u,v in Y. Thus the graph retains genuine
doubled middle-coordinate displacements.

## Exact identity

    2 |rightCoords| + |collisionEdges|
        = 6 |X| + 2 |tripleCoords|.

Counting each full row yields 3|X| incidences. An output of fibre
size k=1,2,3 uses k(k-1) ordered collision edges. The elementary
identity 2+k(k-1)=2k+2*[k=3] and the disjoint edge inventory give the
formula. It is exact, with no interval length or probabilistic
assumption. With a prescribed output superset Z the corresponding
inequality holds. In the saturated three-row case |Z|<=6 the complete
row graph is forced and every collision is a pair, not a triple.

Two literal Lean controls have the same abstract complete graph on
three rows: X={0,6,8},Y={0,1,4} has six output coordinates and no
triple; X={0,4,10},Y={0,2,5} has seven output coordinates and one
triple. Both full rectangles have distinct gaps. The graph alone
cannot recover output cardinality: the output-labelled cliques or
the triple correction must be retained. Shifting middle coordinates
by K and right coordinates by 2K makes all APs strictly increasing
without changing these counts.

## Bridge and scope

This creates an exact structural equality case for AP projection
budgets, rather than the scalar projection inequality. For f3(12)
the regular actual case was independently closed in #22 and the
aligned case/assembly are separate. The new identity does not itself
close them. It can constrain full three-column rectangles appearing
in larger deficient-neighborhood profiles; an actual extraction of
such rectangles and an estimate on admissible overlap graphs remain
owed. No historical priority assertion.

## Verification

Use Lean 4.35.0-rc2, Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55. Local scoped compilation
with warnings fatal and transitive axiom auditing; CI rebuilds the
unchanged DistinctGapTen dependency and APCollision.lean. Independent
normal and optimized Python compare exact finite counts and fixture
boundaries. No root Lake build or separate leanchecker claim.
