# Open 3N through sixteen labels

This extends the three-shape reduction of #72. The previous 14-label replay
has not been extended to cover sixteen. The new threshold statement still
takes `Coverage16` as an explicit hypothesis.

## Removing a fourth middle hit

Write A for the union of available multiples and D for the active labels.
For a Hall deficit through sixteen labels, |A| ≤ 15 and |A| ≤ |D| even
after removing the aligned N, whose two marks can remain in A.

Fix an active a and let S consist of the marks not divisible by a.
For a pair in S with positive difference g, read g/2 (integer division)
if a divides g or g > N, and read g otherwise. This is a single-valued
map, so its image has at most |S|(|S|−1)/2 elements.

For another active b, take its first three consecutive multiples in the
open window. Unless a divides b, adjacent multiples cannot both be on
the grid of a. Two adjacent off-grid marks recover b directly. Otherwise
the pattern alternates.

* Off, on, off gives a gap 2b. If 2b ≤ N and a does not divide 2b,
  a fourth mark exists and it and the third are both off the grid.
* On, off, on implies a divides 2b. If 4b < 3N there is a fourth mark
  off the grid, so the second and fourth recover b.

Thus the only exceptions are multiples of a and half-integral ratios
with 4b ≥ 3N. Suppose 3a < N and at least ten marks are on the grid.
Necessarily 3N ≤ 16a, since otherwise sixteen multiples of a fit.

* When 3N ≤ 11a, at most four exceptions occur. The possible doubled
  ratios are 2, 4, 6 and at most one of 5 and 7. There are at most five
  off-grid marks.
* When 3N > 11a, at most seven exceptions occur, with doubled ratios
  in {2,4,6,7,8,9,10}. At least eleven grid marks leave at most four
  off-grid marks.

In both cases the pair count plus the exception count is strictly below
the grid count plus |S|, contradicting |A| ≤ |D|. This proves
`Data.sparse`. Four middle hits imply 3a < N and at least three hits
on each outer band by #72's two-cut budget. Hence four are impossible.
Also 10a < 3N would force ten hits, so every deficient subfamily contains
only labels with 10a ≥ 3N.

## Same-window deletion and the remaining search

`PacketRanks.strip_small` states the equivalence of matchability before
and after deleting all labels with 10a < 3N. The origin and scale stay
fixed. Restoring the labels can require reassigning the others.

For n marks with band sizes l,m,r and alignment bit s, a search needs
q=n+1−s distinct left and right cut edges. The first middle index cannot
use the final middle rank when aligned. Thus q ≤ l(m−s) and q ≤ mr.
The file `room.py` counts the profiles passing both necessary tests.
This count is computational. `Search.room` proves the inequalities.

The remaining obligation is to prove a clash for every surviving ordered
family. A profile merely counts band sizes. It can contain many families.
The gap enumeration for fourteen is external evidence only.

`Apex16.lean` uses #76's floor argument with this smaller shape list.
The workflow imports the existing seventeen-label obstruction from
Svyable/erdos-650 at 3acb8b6f055d35bfe391f93efc6a95daa966e903.
This work concerns the 3N variant, with no claim of historical priority.
