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
