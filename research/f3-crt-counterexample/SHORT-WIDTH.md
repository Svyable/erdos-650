# Exact short-width matching

This is a distinct strict-open-window variant of Erdős #650. It does not settle
any remaining case at width 3N, and does not claim priority.

For m positive labels and real w < 2, the guaranteed number of matches is:

| Width multiplier | m = 1 | m ≥ 2 |
|---|---:|---:|
| w < 1 | 0 | 0 |
| w = 1 | 0 | 1 |
| 1 < w < 2 | 1 | 1 |

For m = 0 it is always zero. Lean proves the full predicate equivalence
`Erdos650ShortWidth.exact_guarantee` and the least failing cardinality
`Erdos650ShortWidth.first_failure`. The start is any real x ≥ 1 and the
labels lie in {1, …, N}; N need not be an actual label.

The upper witness below width two uses an interval centered at a common
multiple of a block of consecutive labels. Choose the block far enough out
that half the interval length is strictly less than the smallest label.
No two multiples of any one label can then occur, and the common multiple
is the only possible mark. Below width one, start the interval at 1 and put
the entire block beyond its upper endpoint.

For the lower bound, a row whose step is strictly shorter than the window
contains a multiple strictly inside it. At width one, two distinct labels
guarantee that at least one is below N. For a single label at width one,
(1, 2) with label 1 is the sharp open-endpoint obstruction.

Replay from this directory using the pinned package:
`lake env lean -DwarningAsError=true ShortWidthExact.lean`.
