# Three-pool chain saturation: a magnitude-independent obstruction

Scope: the digit gadget P in W x V, S containing w+v, distinct code
d=2w+v, with pool budget |W|+|V|+|S| < |P|. This is precisely the
combinatorial input to the existing f3_le_of_gadget adapter, not a
description of all actual open-3N Hall obstructions.

## Product chain bound (written proof)

For ordered pools of sizes a,b, partition the a x b grid into disjoint
monotone chains: remove the first remaining row followed by the last
remaining column, then repeat on the remaining rectangle. The chain
lengths are a+b-1-2i for 0<=i<min(a,b). Along any such chain, w+v is
strictly increasing, so at most c entries can hit a c-element sum pool.
Hence |P| <= C(a,b,c) = sum_i min(c,a+b-1-2i).
The same inequality with any permutation of the pool sizes follows
by using (w,s) with w descending and s ascending, or (v,s) with v
descending and s ascending. In those coordinates the third pool is
s-w or s-v, strictly increasing on a monotone chain. All pair
projections are injective because s=w+v.

The profile arithmetic (independent Python and Lean formulation) leaves
only the following unordered profiles at budgets <= m-1:
14: (4,4,5).
15: (4,4,6), (4,5,5).
16: (3,6,6), (4,4,7), (4,5,5), (4,5,6), (5,5,5).

## Equality kills the two four-pool profiles

At (4,4,5) and m=14, project to the two size-4 pools, reversing
one axis if the dependent coordinate is a difference. The 4x4 grid
has 14 selected cells and two missing cells. Every monotone path
from (0,0) to (3,3) has seven cells, and at most five selected cells
because the dependent values strictly increase. Thus both missing
cells belong to every path. The two extreme boundary paths intersect
only at the corners: precisely (0,0),(3,3) are absent.
Every maximal monotone path now visits all five allowed dependent
values in increasing order. Every interior cell belongs to a path;
therefore the dependent value is constant on each rank i+j=1..5.

At (4,4,6) and m=15, the identical reasoning says the sole missing
cell is a corner, and every path visits the six dependent values in
order. In particular all interior ranks again have a single value.

In each orientation, two rank equalities force a code collision
(the labels i,j below are 0-based, all displayed cells are interior):
* W,V increasing, dependent s=w+v. Rank 1 gives w0+v1=w1+v0,
  rank 2 gives w0+v2=w1+v1. Therefore code(0,2)=code(1,0).
* W descending, S increasing, dependent v=s-w. Rank 3 gives
  s2-w1=s1-w2. The code is w+s, so code(1,1)=code(2,2).
* V descending, S increasing, dependent w=s-v. Ranks 1 and 2
  give s1-v0=s0-v1 and s1-v1=s0-v2. The code is 2s-v,
  so code(2,0)=code(0,1).

Contradiction to distinct codes in every orientation. Thus there
is no 14/13 digit gadget at any integer magnitude. For 15/14 only
(4,5,5) remains. These are written proofs; ChainProfile.lean
formalizes the finite profile arithmetic, 14-corner saturation,
strict five-rank rigidity and the three collision implications.
The full sorted-pool/path adapter is not yet formalized, and the
actual-window-to-digit-gadget implication is not established.

## Bounded exact search (computational)

Translate W,V separately so min W=min V=0; this shifts S and codes
by constants and preserves all cardinalities and code collisions.
For each W,V in [0,L], enumerate all subsets containing 0 and apply
the chain-profile prune. For every possible sum s construct a bitmask
of distinct codes from pairs with that sum. Selecting <=c sum levels
is exactly selecting <=c masks whose union contains at least m bits.
The depth-first search exhausts include/exclude branches and prunes
only by total union cardinality and the sum of the largest remaining
mask sizes. No floating point, no probabilistic sampling.

L=12 unpruned cross-check: 12,157,347 eligible pairs, 626 exact
queries, 1,766 DFS nodes, no witness.
L=14 chain-pruned: 13,887,237 eligible ordered pool pairs,
722 exact queries, 2,174 DFS nodes, no witness for 14,15,16.
Positive control P17 has 17 distinct codes, budget 16, pool sizes
6,4,6 and normalized coordinates in [0,14]. This is not a negative
result for arbitrary integer magnitudes at 15 or 16. It does not
establish f3(14)=14.

Next flip: kill (4,5,5) without a coordinate bound and separately
show an actual minimal deficient window admits a regular
three-pool representation, or handle the nonregular windows
directly. Keep those two obligations separate.
