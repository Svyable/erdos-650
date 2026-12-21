# A second bound for the uniform sieve

For a grid with injective occupied differences, let H be the set of missing
cells and h its size. Write D for the number of ordered pairs of distinct
holes with equal difference. Use the smaller of the existing bound
min(l,r) h and the new bound 2h + D. Both bound the ordered sum collisions.

In each difference fiber at most one cell is occupied. Each hole can
therefore meet at most one occupied cell in either order. All remaining
pairs are counted by D. Crossing the columns of a sum collision is reversible,
so the same bound applies to the occupied sum collisions. The existing
convexity argument gives the sieve for every natural t.

The separate count matters when the holes have distinct differences.
For instance L = {0,1,3}, R = {0,3,7} with (0,0) removed gives eight
distinct occupied differences and two ordered sum collisions. The old
allowance is three and the new allowance is two, attained.

Inspired by the ordered collision accounting in [Anthropic's Chan–He formalization](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/3sum-apsp/ThreeSumApsp/Sec3/Theorem21a/ChanHe/Collisions.lean).
The cross map and fiber counts already belonged to CollisionBound.lean.
This refinement uses no external proof imports and requires the actual
hole differences to obtain D. It does not close the general window problem.
