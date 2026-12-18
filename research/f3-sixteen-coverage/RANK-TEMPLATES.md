# Reuse a clash across rank embeddings

The proof-tree rule `Refute.of_rank_template` instantiates a clash proved
on compressed ranks. It checks an increasing rank map, its window bound,
and actual containment of all reindexed rows in the current prefix.
It never recovers incidences from independent count histograms.

`widthTemplate_clash` is an eight-rank core with four rows, obtained by
compressing the existing width control. It uses an arithmetic-progression
identity and the fact that a selected step is shorter than every
two-cut span. Its proof is stored once and works with arbitrary gaps
inserted between the ranks.

In a fifteen-mark (5,5,5) profile there are 1,000 order embeddings of
this core's three left, three middle, and two right ranks into the
respective bands. Restricting the three used middle ranks to the first
four leaves 400 placements in the aligned shape. These are counts of
core placements, not of rejected full packets or certificates of
profile coverage. The eight ranks need not form a contiguous span.

A certificate generator can intern a core by its normalized rows and
return only the ordered map plus the prefix-membership witness on a
cache hit. Soundness does not require the cache to find every pattern.
The full proof-tree forest and exact threshold are still open.

## Reversed order of two four-hit rows

Two four-term progressions starting at the same mark cannot have their
second marks and last marks in opposite orders: the last mark is the
start plus three times the step. The general rule and a seven-rank
two-row instance are proved by `four_hit_order_clash` and
`fourHitTemplate_clash`. Its instances can be pruned at the pair level.

The four-row synthetic control also has a positive linear certificate:
`(x 2 - x 0) + 3 * (x 4 - x 3) = 0`. The gap-fusion replay did not
reject that control; the two-row rule is cheaper than its four-row
certificate. Neither proves that all surviving packets are covered.

## Three-row slope cycle

The normalized core uses one row each of lengths four, five and three.
Endpoint nesting forces `2*a < 4*b`, `3*b ≤ c` and `2*c ≤ 3*a`.
The product of the caps is one, so the strict edge makes their cycle
impossible. `triangle_step_caps` also checks cycles with product below
one. All three row pairs have explicit increasing integer realizations
with distinct slopes; these are controls for the row-equation test, not
claims about a full Hall model.

`Refute.of_triangle` checks an increasing embedding and row membership,
then closes that branch without enumerating any descendants. The
certificate does not assume consecutive marks or an exact profile.

## The exterior marks of long rows

A long row is not just a five-term progression. The real Hall model
forces it to extend to seven terms within the same rank window.
`Realizes.seven_points` derives the exact steps. `Model.reject_outer_pair`
reduces a contradiction to checking the finite possible exterior ranks.
The fixed fifteen-mark control survives the truncated row equations but
cannot fit the forced rank-zero endpoint: the long row and a short row
then give different ranks to the same double gap.

In the external pair-only scan, the extension cut rejects 164,185 of
818,167 surviving pairs across 37 fourteen-mark profiles, and 398,113
of 1,917,367 across 48 fifteen-mark profiles. Replay:

    c++ -std=c++17 -O3 -Wall -Wextra -Werror outer_pair_scan.cpp -o /tmp/outer_pair_scan
    /tmp/outer_pair_scan

The scan uses a necessary ordered-interpolation test on extended APs,
not a full feasibility test. Its counts are not Lean certificates, do
not include full families, and do not establish a search speedup. The
outer-rank cut uses actual window bounds, so it cannot be blindly
reindexed like a core depending only on its visible rows.

The scan also compares triangle counts before and after the extension
cut. At fifteen marks, triangle candidates fall from 48,383,368 to
34,103,279. Applying the earlier truncated slope-cycle check removes
20,784 further triangles; 59,762 of its original 80,546 hits had already
been removed by the outer-pair test. At fourteen marks, the counts are
15,470,175 to 11,089,268, then 5,759 further slope-cycle cuts. A triangle
whose three pairs admit completions need not admit one *common* choice
of outer ranks. The scan does not yet test that agreement.

### Shared completions and matched search trees

Every row must use one common completion across its neighbors. The scan
checks triangles using bit masks of compatible endpoint choices. The
shared-choice cut rejects 385,116 further triangles at fourteen marks and
1,298,137 at fifteen marks, all surviving the earlier truncated slope
cycle test. `Model.shared_outer_control` verifies a representative
obstruction: two neighbors force the same exterior mark to two
different ranks. These are triangle counts, not additional tree savings.

For the fifteen-label target (fourteen marks), run:

    c++ -std=c++17 -O3 -Wall -Wextra -Werror outer_tree_ab.cpp -o /tmp/outer_tree_ab
    /tmp/outer_tree_ab --14
    /tmp/outer_tree_ab --14 --outer
    /tmp/outer_tree_ab --14 --reverse
    /tmp/outer_tree_ab --14 --reverse --outer

The last column is visited nodes. Across all 37 eligible profiles:

| Row order | Baseline | Outer pair cut | Reduction |
|---|---:|---:|---:|
| Forward | 1,399,024 | 1,046,004 | 25.23% |
| Reverse | 5,540,567 | 3,945,242 | 28.79% |

All four runs found zero unresolved leaves. Reversal changes the tree,
not the problem. The search benchmark does not include the shared
triangle cut and does not discharge the Lean coverage obligation.

### Arithmetic supports, not whole-tree nodes

Run `./outer_tree_ab --outer --14 --supports` for the forward 15-label replay.
Of the 1,046,004 visits, arithmetic closure cut 342,438 (including the one
terminal leaf). There were 306,894 distinct original rank tuples, 235,708
after dense order renumbering, and **9,497** after greedy row deletion followed
by dense order renumbering. Deletion rechecks the contradiction after every
step; the remaining support need not be globally minimum. 255,346 of the
342,438 cuts use three or four rows after deletion.

`Model.reject_shadow` in `RankShadows.lean` transports a refutation using
row equations, strict coordinate order, and distinct step lengths across any
order-preserving rank embedding. The C++ counts are not Lean proofs of the
individual motifs. The color-only work is separate (236,327 terminal color
returns and 467,238 parent-prefix color returns in this replay); neither
these counts nor the arithmetic supports establish tree coverage.

Identifying a minimized shadow with its rank reversal and exchanging row
ends reduces the 9,497 patterns to **8,414**. `Model.mirrorShadow` checks
the transport by negating the reflected coordinates. This symmetry is for
arithmetic shadows only, not a quotient of the whole Hall tree.
