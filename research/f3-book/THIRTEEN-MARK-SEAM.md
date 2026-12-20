# Third-row test: the 13-mark seam

**Computed reduction, not a kernel proof of the interval theorem.** This
is part of Sven Hardy Benson's upper/lower-bound pincer. It combines the
written short-step and pair-union reductions with an exhaustive exact
integer checker for a particular remaining shape.

**Result.** A deficient family with at most 16 labels cannot contain
two rows whose union has 13 marks and whose intersection has at least
two. The scan allows more rows than the actual multiple model. Across
33,150 endpoint cells and 13 surviving reduced anchor ratios, its
upper capacities with 0, 1, 2 exterior marks are respectively 7, 8, 10
labels (including the exceptions below); deficiency would require
14, 15, 16 labels in the maximal-budget argument. More precisely,
a family with q labels has at most q-14 exterior marks and q≥14.

## Why the finite scan is exhaustive for this shape

Let d<e be the anchors, let g=gcd(d,e), and put d=ag,e=bg. By the written
[short-step exclusion](SHORT-STEP.md), 10d≥3N, so a full d-row has at
most ten hits. At least two common marks put a positive multiple of
bd between two of its hits, so b≤9. Also e≤N implies 3b≤10a.
Enumerate coprime 1≤a<b≤9 obeying this inequality.

Use units g/6. The two anchor steps are integers A=6a and B=6b. Translate
both endpoints by a multiple of their common period 6ab so the left
endpoint lies in [0,6ab). This translation preserves both anchors
exactly. For other rows we deliberately relax the multiple condition
to an arbitrary arithmetic-progression phase, so translation cannot
lose a genuine row.

For each endpoint, use the singleton {j} or the open cell (j,j+1)
containing it. A midpoint is only a representative used to read strict
membership of integer grid points; it is not assumed to be the actual
endpoint. Enumerate the right endpoint through twice the maximum width
10A, plus two half-grid indices for the open-cell slack. For each pair
of cells take the lower and upper bounds Wlo,Whi on the true window
width. The true width is 3N in the original units; an actual grid step
f must satisfy Wlo≤10f and 3f≤Whi. These are deliberately inclusive
bounds. Keep only anchor pairs with exactly 13 union points and at
least two common points (equivalently, at least 15 hits counted with
multiplicity).

A row with at least three hits and at least two in the core has integer
step in the g/6 grid. If it has three hits this follows from an index
gap of one or two. If it has four or more hits, its first four contain
at least two core marks since there are at most two exterior marks;
the index gap is at most three. In each case the core difference is
a multiple of g, and dividing by 1, 2, or 3 stays on the grid. A core
hit fixes a grid phase. For each allowed step, enumerate every phase
through a core hit, retain its full strict-window row, and group it
by its exterior set. For each possible exterior set of size at most
two, count distinct steps from all groups contained in it, not the
number of rows or phases. Unknown exterior points can add no grid
row and are covered by the exception budget.

There are only two exceptions. A row with at most two hits has step
N, hence costs at most one label. A row with three or more hits but
only one core hit can exist only with two exterior points, and has
exactly three hits. The fixed exterior pair has gap f or 2f. For a
full three-hit row, 3N≤4f and f≤N, so the step and double-step gap
intervals are disjoint: the pair allows at most one such label.
A row with zero core hits and at least three hits is impossible.

## What this removes

The earlier [pair cap](TWO-ANCHOR.md) is 13. If a row with at least
eight hits coexists with one with seven, the larger step cannot
have eight or more hits: the general two-row union bound would
force at least 15 marks. So the seven-hit row is the larger step,
and that same bound forces at least 2·7−1=13 marks. The sum of hits is at least 15,
so at least two are common. The seam checker rules it out. Together
with the two-eight-hit exclusion: **if one row has at least eight
hits, every other row has at most six**.

Cases with both rows having seven hits and only one common mark are
not resolved by this scan. Neither is the full Book lower bound.
Reproduce with `node research/f3-book/third-row-seam.cjs`.
