# Ordered-rank saturation: exact eight-AP capacity on eleven coordinates

Scope: a new finite bound relative to the pinned #17 proof, not f3(12).
Parent a3caf0bb76ec4dba8813a83286700ab7b1ec87bf.
No historical priority or external submission claim.

Use three finite integer coordinate sets X,Y,Z and P subset X x Y.
Every (x,y) in P has 2y-x in Z; signed gaps y-x are injective.
If |X|+|Y|+|Z|<=11, then |P|<=8.
The bound is attained by an abstract AP family, not asserted
attainable by the actual Good divisor-family adapter.

Proof: each two-coordinate projection is injective. A putative
nine-AP family forces each coordinate inventory at least three.
If two are size three, the corresponding pair projection
saturates. For two endpoint inventories this contradicts
full-rectangle sum capacity. For first/middle or middle/last,
the entire 3x3 grid is present. Three monotone length-five paths
in its 2y-x sumset must occupy the same five ordered ranks, since
the third inventory has size at most five. Their equal ranks force
a repeated gap. Lean proves this directly via order-isomorphism
ranks, without an inverse-additive theorem.

Otherwise the size profile is a permutation of (3,4,4). Encode
the endpoint grid by ordered row/column ranks and the rank of
each occupied cell's sum (twice the midpoint); zero means absent.
Rows are strictly increasing on occupied cells. Comparable cells
have increasing colors; an equal-color pair forbids both crossed
cells being occupied by injectivity of signed differences. The
finite enumerator incrementally appends all compatible rows.
Completeness is proved, not inferred from testing. For 3x4 with
4 colors and nine cells, all three row degrees are three, and
kernel evaluation proves the grid list is empty. For 4x4 with 3
colors and nine cells, all degrees are 2 or 3 and the finite
enumerator has exactly two survivors. Exact integer sum equations
force equal signed differences of occupied cells in each pattern.
No restriction on the magnitudes of the original integer coordinates
is used. This corrects the former bound nine to eight.

ActualBridge imports the unchanged parent F3TenEndpoint good_model
and sum_cost. For 12 distinct divisors with at most 11 neighbors,
the regular case has Good count at most eight and the aligned
case retains the parent's stronger count at most six. Thus the
selected pair demand is >=43 in BOTH cases, improving the regular
bound 41 in #17. A universal actual-pair upper bound <=42 now
suffices, together with the certified eleven-label theorem, to
close f3(12). That inequality is not proved here. Do not conflate
the abstract sharp AP witness with actual divisor-neighborhood data.

Verification: Lean 4.35.0-rc2, Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55. All four new modules
compiled locally with warningAsError=true, exit0; 23 named reports
(13+6+3+1) standard axioms only. Exact committed source blobs match
the compiled files:
RankGrid 86e56449193e36282df886746c9a73be210dc52d
RankGridAdapter 120e4139ce76a2fe6a05543de437d046ec16ddc8
RankGridApex b64590f86c9d327a568a003480b5e9bfdad3e763
RankGridSharp fa06f9c797d4c3f9816e9f7eeb34be83ebe17bf7
The six parent modules were freshly rebuilt in the staged directory.
This is source-specific local verification, not a detached
whole-head replay or green remote CI claim. Kernel decide is used
for finite pattern classification and the sharp witness; no
native_decide, admitted proofs, custom axioms or full Lake build.
No independent referee or novelty review. No merge.

Replay: F3_ELEVEN_MATHLIB=/absolute/path/to/pinned/mathlib bash research/f3-rank-grid/replay.sh
