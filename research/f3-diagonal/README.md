# Sixteen cells and the first pure deficit

Theorem `Erdos650PureThree.Profile.grid` in Grid.lean proves the following for arbitrary integer coordinates. Let E be a set of q ≤ 16 cells in L × R. If the occupied differences are distinct and S contains all occupied sums, then

    q ≤ |L| + |S| + |R|.

The formal statement uses a sorted list L, a duplicate-free list S and a duplicate-free list E. Repetitions in R are harmless. It constructs the difference inventory internally. No rank enumeration is needed.

## Why count pairs?

Write l, m, r for the three inventory sizes. If h_d holes have difference d, the single-representative argument in Count.lean gives

    q − m ≤ ∑ h_d(h_d+1)/2.

This yields the four-by-five result in Applications.lean. With four holes, a split across diagonals costs at most seven repetitions. A single diagonal costs at most six by the exact formula since at most four rows align. Thus 16 occupied cells require nine sums. Sharp.lean gives equality in the general triangular bound with the first h+1 powers of two, deleting all diagonal cells except (1,1).

Here is what happens on the seven residual profiles of [#48](https://github.com/Svyable/erdos-650/pull/48). The first bound requires at least q−m tickets. That is feasible numerically in every row. Count all unordered equal-sum pairs C instead. Columns at right are integer bounds from the proof below.

| q | (l,m,r) | holes | q−m | C at least | C at most |
|---|---|---|---|---|---|
| 14 | (5,3,5) | 11 | 11 | 26 | 17 |
| 15 | (5,3,6) | 15 | 12 | 30 | 24 |
| 15 | (5,4,5) | 10 | 11 | 21 | 16 |
| 16 | (4,4,7) | 12 | 12 | 24 | 19 |
| 16 | (5,4,6) | 14 | 12 | 24 | 22 |
| 16 | (5,5,5) | 9 | 11 | 18 | 17 |
| 16 | (6,3,6) | 20 | 13 | 35 | 32 |

## The four-row argument

On each nonempty difference diagonal d in the rectangle, take the n left coordinates as vertices. Join x < y when (x,y+d) and (y,x+d) are both occupied. Each edge realizes the sum x+y+d twice. Crossing is reversible, so the edge totals give C. Each diagonal has at most eight edges since different edges there use disjoint pairs of occupied cells. Charge n−1 holes to it. Distinct occupied differences guarantee that this charge is available.

On four vertices a < b < c < e, the only possible tie among the six candidate sums is a+e = b+c. This would give both b−a = e−c and c−a = e−b. In each of these two disjoint pairs of edges at most one can be realized, since the forward crossings would repeat an occupied difference. Thus a tie leaves at most four edges. Without a tie there are at most m. On five vertices sum the five four-vertex bounds and divide by three, since every edge occurs three times.

For m ≤ 4 the caps for n = 1,2,3,4,5,≥6 are 0,1,3,4,6,8. Thus 5C ≤ 8H where H is the sum of the charges. For all m we have C ≤ 2H by the eight-edge cap and the complete-graph bound for n ≤ 4. When m ≤ 5, equality forces H even. Indeed on four vertices there are at most five edges, and the only positive charge permitting equality is four.

## Finishing without a profile list

For each sum multiplicity b and integer t ≥ 0, (b−t)(b−t−1) ≥ 0. Summing gives

    2tq ≤ 2C + t(t+1)m.

A deficit would give k = q−m ≥ 1 and

    4(H+q) ≤ 4lr ≤ (l+r)² ≤ (k−1)².

Profiles.lean checks k from 1 through 16 with t from 1 through 5 and the preceding charge bounds. Grid.lean proves the accounting inequalities from actual cells, including the injection of the ordered collisions into directed edges.

## Open 3N windows

A row with first offset x and step a satisfying 0 < x ≤ a ≤ N and x+2a < 3N ≤ x+3a has its three marks strictly inside the three successive bands. Send it to (x,x+2a). Its difference is 2a, and its sum is twice the middle mark. The three inventories are disjoint before doubling. Thus `pure_three` proves the mark bound. If the aligned label N has only the two cut marks, `aligned_cuts` removes both marks before applying this inequality and recovers two additional marks. The data for `seventeen` come from the [#45 witness](https://github.com/Svyable/erdos-650/pull/45), with the common origin checked by remainders.

The remaining problem for a short proof is a deficient family containing a row with four or more hits. Applying the grid argument to a chosen triple in such a row requires a new justification for the band and inventory conditions.
