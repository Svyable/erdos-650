# Open 3N, sixteen labels

The files here adapt the ordered cut argument of #72 (1ca326b). They use
the pinned Good and f3 definitions and the actual CRT theorem on main.
The floor of the real offset gives a subwindow. Coverage is outstanding.
Apex.threshold is in the PacketRanks namespace. No priority claim.

## Excluding four middle hits by decoding pairs

Take n ≤ 15 marks A and at least n distinct active labels D. For each
label b, all its multiples in (k,k+3N) belong to A, 0 < b ≤ N, and if
b=N then N does not divide k. The last condition holds after the aligned
exception is removed. Suppose a label a has first middle hit u and
u+3a ≤ k+2N, with k+N < u. Thus 3a < N. The ten consecutive multiples
from u−3a through u+6a are strictly inside. Write U for the marks not
divisible by a, and t for their count. Then t ≤ n−10.

For a pair of outsiders at distance d, return d/2 if a divides d or
d>N, and return d otherwise. Each pair returns at most one label.
Every unreturned b satisfies

    a divides 2b, and either a divides b or 4b ≥ 3N.

Indeed suppose a does not divide b. The first three multiples x,x+b,x+2b
strictly after k are inside by activity. Consecutive outsiders would
return b. If the middle is an anchor (a multiple of a), both ends are
outsiders. Their distance 2b must be at most N and not divisible by a.
Then x+3b is inside and is an outsider too, impossible. If the middle
is an outsider both ends are anchors. Hence a divides 2b. When 4b<3N,
the fourth multiple is inside and is an outsider, so the second and
fourth return b.

Write i=2b/a for the positive integer index of an unreturned label.
If N<4a, i≤7. Odd i require 2ia≥3N, excluding 1 and 3. If 2N<7a
then 7 is impossible, otherwise 5 is impossible. At most four indices
remain. Thus n ≤ 4 + choose(t,2) < 10+t ≤ n for 0≤t≤5.

If N≥4a the first eleven multiples strictly after k are inside, so
t≤n−11. Also 3N≤16a, since otherwise sixteen such multiples would
be inside. Hence i≤10 and again 1 and 3 are excluded. Now
n ≤ 8 + choose(t,2) < 11+t ≤ n for 0≤t≤4.

This argument uses no minimum-label assumption or residue-compatible
choice of origin beyond the stated activity condition. It rules out
the fourth shape only. The other three shapes still need coverage.
