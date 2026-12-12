# Crossed-row and full-rectangle capacity

Parent: Svyable/erdos-650 PR #16, certified commit
75acddd7b94d3f491359502b0f54f853f3707e62. This packet is a bridge towards
f3(12), not a proof of f3(12). It does not modify the parent definition
or claim historical priority.

## General bridge

Let P be a finite restricted grid in A × B over the integers. Suppose
the sum of each selected pair lies in C, and differences on P are
injective. For two distinct rows a,b, write U,V for their selected
column sets, and X=a+U, Y=b+V.

If z=a+u=b+v is a common sum, then a-v=b-u. Both crossed cells cannot
be selected. Therefore
X∩Y ⊆ (b+(B\U)) ∪ (a+(B\V)).
Counting the intersection and the union gives

    2(|U|+|V|) ≤ |C|+2|B|.

This holds for arbitrary finite column sets. A nontrivial equality:
a=0,b=3, B=U={0,1,2,3}, V={0,1,2}, C={0,1,2,3,4,5}.
The shared sum is 3 and the seven differences are distinct.

Stronger structural formulation: any fully selected rectangle A'×B'
has injective sums, because a sum collision yields a difference
collision on crossed cells. Hence |A'||B'| ≤ |C|. In particular

    2 |U∩V| ≤ |C|.

The full 2×2 grid on {0,1} falsifies this inequality if distinct
differences are dropped: four pairs fit into three sums. The same
example falsifies the numerical row bound (8 > 7). The Lean core
includes the full-rectangle counterexample.

## AP bridge

For (u,v) representing the AP (u,v,2v-u), change to endpoint
coordinates (u,2v-u). The sum is 2v and the difference is -2(v-u).
Both pair injection and distinct differences transfer.

If the three coordinate sets have total size ≤11, ten APs would force
one of the size patterns (3,4,4), (4,3,4), (4,4,3): each pair projection
is injective. For a 3×4 endpoint grid with four possible sums, each pair
of rows uses at most six cells, so all three rows use at most nine.
For a 4×4 endpoint grid with three possible sums, each row has at most
three cells and no two can both have three. Total ≤9. Endpoint swap
handles the remaining pattern.

Thus ap_eleven_capacity proves ≤9, down from the raw pair-projection
bound of 12. This is not a sharpness claim. The independent bounded
grid enumeration observed maximum eight in both relevant shapes; it
does not prove the universal bound eight.

## Exact arithmetic bridge

ActualBridge imports the unchanged F3TenEndpoint good_model, which
produces the actual three coordinate sets and injective gap family.
The new bound yields t≤9 for every divisor family with ≤11 neighbors.
The aligned endpoint supplies two distinct excluded interior anchors,
leaving ≤9 coordinates. The parent's distinct_gap_nine_points gives
t≤6 there.

For |S|=12 the selected slot cost identity P+2t+4r+h=60 and r,h≤1
imply these necessary demands:
- r=0: P≥41.
- r=1: P≥43.

The scalar gate says P≤40 in the first case and P≤42 in the second
would suffice to exclude a twelve-label Hall obstruction. The actual
pair bound is not proved here. The certified eleven-label theorem
forces any hypothetical twelve-label Hall obstruction to have eleven
neighbors. No conclusion about #460 follows.

## Reproduction

With Lean 4.35.0-rc2 and Mathlib at
065356127b1dc0016f66b7283ce0ce2c4055aa55 (dependency cache prepared):

    F3_ELEVEN_MATHLIB=/absolute/path/to/mathlib bash research/f3-crossed-row/replay.sh

The replay uses a temporary directory, recompiles four parent and two
new modules with warnings fatal, scans for proof admissions, audits
printed transitive axioms, and compares normal and optimized Python
outputs. The small grid tests are controls, not proof premises.
Exact-head certification is recorded separately in the PR after replay.
