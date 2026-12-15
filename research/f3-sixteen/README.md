# Open 3N matching through sixteen labels

This is a conditional reduction to one bounded family of linear feasibility problems.
The remaining premise is PacketRanks.Sixteen.Coverage. The original open 2N
problem is separate. No historical priority claim is made.

## Two unordered marks recover a stride

Use the active label set D and the union A of the marks, after deleting the
exceptional label N when it divides the left endpoint. The two anchors remain.
Write n=|A|≤15. A Hall deficit gives |D|≥n. Fix ANY a in D. Call a mark off
the grid if it is not divisible by a. Let t be the number of such marks.

For each b in D there are at least three consecutive b-multiples in the
open interval. If a divides b, set b aside. Otherwise no two consecutive
b-multiples can both be on the grid. Whenever two consecutive off-grid
marks occur, charge their pair to b. Otherwise the first three alternate.

* Off/on/off gives an off-grid gap 2b. If 2b≤N and a does not divide
  2b, a fourth multiple exists and is off-grid, giving an adjacent pair.
* On/off/on implies a divides 2b. If 4b<3N the fourth multiple is
  off-grid, giving gap 2b. Otherwise set b aside.

The decoder sends a positive gap g to g/2 if g>N or a divides g, and
to g otherwise. This makes all charges injective, including mixed full
and half gaps. Thus

    |D| ≤ t(t−1)/2 + number of possible exceptional codes.

For 3a<N<4a the codes 2b/a are 2,4,6 and at most one of 5,7. The
choice between 5 and 7 depends on whether 3N≤10a. For 4a≤N<6a
the enlarged set is 2,4,6,8,10,7,9,11. Larger N would force at least
17 grid marks.

If there were ten grid marks in the first range, t≤5 and
t+10≤n≤4+t(t−1)/2, impossible. In the second range at least eleven
grid marks are forced, so t≤4 and t+11≤n≤8+t(t−1)/2, also impossible.
Therefore for 3a<N there are at most nine grid marks. Consequently
3N≤10a. Four middle hits would force 3a<N and at least three hits in
each outer band by the two-cut budget, contradicting the nine-mark cap.

## What remains

Wide.lean extracts one of the original three shapes, retains the actual
window geometry and requires every translate by −9 through 9 steps that
falls strictly inside the window to be marked. No other translate can
fit by the stride floor. Reduction.lean builds a single layout of distinct
steps and preserves the earlier search and gap constraints. For each
fixed rank family the remaining conditions reduce to Boolean combinations
of linear constraints on the coordinates, with no absolute search cutoff
on N. The variables x(0), …, x(n−1) are ordered offsets and x(n)=N.

Apex.lean combines a proof of Coverage with the exact seventeen-label
counterexample at the pinned main revision. It uses floor rounding at
the left endpoint and proves the result for the canonical real-window
definition, including all smaller sizes. Coverage itself is not proved.

Barrier.lean gives an obstruction to extrapolating the earlier search.
Its concrete sixteen blocks satisfy Search with fifteen marks and have
no Clash. Their two endpoint triples have distinct common steps across
blocks. Nevertheless no realization can obey all window inequalities.
This is a counterexample only to the rank-only coverage strategy.

Run the dedicated sixteen-layout workflow for the pinned dependency
checkouts, fatal warnings, axiom checks and kernel replay.

## Three-block rejection rule

Let the first triple of p have ranks (i,u,t), and the second triple of q
have ranks (s,v,j). If v≤u, then

    x(t)−x(s) = x(j)−x(i) + 2(x(u)−x(v)) > N.

Indeed x(i)≤N and x(j)>2N. No marked cut edge of any r can contain
[s,t], since all steps are ≤N. This is Dominance. The barrier uses
(4,8,11) and (5,8,10) to force x(11)−x(5)>N. The block (1,5,11)
requires that very gap to be ≤N.

CutCoverage is an alternative sufficient finite premise. It asks that
every ordered candidate respecting Dominance has a gap clash. We do
not know that these tests alone suffice. The more flexible Coverage
preserves the integer variables for further linear cuts.
