# Two seven-hit rows: the small-ratio seam

Research direction and upper/lower-bound pincer design: **Sven Hardy Benson (Svyable)**.

This is a written reduction with an exact, reproducible finite calculation. It is not a Lean certificate for this slice or an enumeration-free proof. The established threshold theorem is separate.

The [large-ratio argument](SEVEN-SEAM.md) leaves 176 reduced ratios `a/b` with `a<b≤48` and `3b<4a`. Translate the common mark to zero. The smaller stride has at least as many hits on *each* side of zero. Equality of total counts forces both rows to have the same split: `u` negative hits and `6-u` positive hits. In sixths of the gcd, let their strides be `A=6a, B=6b`. The exact endpoint box is
`[−(u+1)A,−uB) × ((6−u)B,(7−u)A]`, with width `6B<W≤8A`.
The anchor union has 13 marks, so there are at most two exterior marks.

A row with at least three hits and at least two core hits has two core hits at index distance at most three: take the first four hits if it has four or more, and all three otherwise. Hence its step is a positive core difference divided by 1, 2 or 3, and its phase is fixed modulo the step. This list lies on the sixth-gcd grid. The previously proved written bound `f≥3N/10`, and `f≤N`, give `3f≤W≤10f`. We retain overcounts, including phases that do not correspond to multiples in the original unshifted problem and steps admissible at incompatible widths in the same endpoint box.

A singleton endpoint `j` has cell index `2j`; `(j,j+1)` has index `2j+1`. The membership of a grid point `z` changes only at left index `2z` or right index `2z+1`. Coalesce consecutive cells between changes. Use inclusive outer width bounds on every coalesced box and never reject a box whose width interval could intersect `(6B,8A]`.

Group candidate steps by exterior mark set, count distinct steps in the union of buckets contained in a chosen exterior set, and add exceptions as in [the earlier seam scan](THIRTEEN-MARK-SEAM.md). At most one step has only two hits (it must be `N`). With two exterior marks, a three-hit row with one core hit has step at least `3N/4`. The exterior gap determines that step: it is either one or two steps, with disjoint gap ranges.

```sh
node research/f3-book/small-seven-seam.cjs
```

| Exterior slots | Upper bound on distinct labels | Labels needed for deficiency if all slots used |
| --- | ---: | ---: |
| 0 | 5 | 14 |
| 1 | 7 | 15 |
| 2 | 9 | 16 |

The calculation covers 890 anchor splits and 411,075 coalesced endpoint boxes. Together with the written large-ratio exclusion, the pair cap and the earlier thirteen-mark seam scan, this leaves **at most one row with seven or more hits** in a deficient family of at most 16 labels. The remaining Book obligation includes the case where all rows have at most six hits.

## A ten-hit anchor (independent of this new scan)

A ten-hit row has step `3N/10≤d<N/3`. A six-hit row would have step `3N/7≤e<3N/5`, so `1<e/d<2`. The pair cap and the earlier thirteen-mark seam scan force at least four common marks, but common marks in the six-hit row are separated by at least two of its steps (since `d` does not divide `e`). Four such marks would span at least `6e`, more than its `5e` span. For a five-hit row, `N/2≤e<3N/4` and it must share at least three marks. Writing `e/d=b/a` in lowest terms gives `2a≤4` and `3/2<b/a<5/2`, forcing `(a,b)=(1,2)`. Thus, apart from a possible five-hit double, all other rows have at most four hits. This uses the earlier seam scan, not a new kernel theorem.
