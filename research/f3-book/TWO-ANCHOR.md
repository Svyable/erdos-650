# Two anchors cannot cover 14 marks

Part of Sven Hardy Benson's upper/lower-bound pincer for the exact open-3N
variant. This is the structural lower-bound lane, not a substitute for the
verified first-failure theorem. The real-window argument is written below.
`TwoAnchor.lean` checks the divisibility collapse, color seam, and slot ledger.

**Reduction.** In a deficient family of at most 16 distinct labels, every
pair of full rows has union size at most 13. Here the window is (x,x+3N),
x≥1 and N a positive integer, and a label f∈{1,…,N} takes every multiple of f
inside the window. Deficiency means the total number m of marks is less
than the number q of labels.

By [SHORT-STEP.md](SHORT-STEP.md) every label is at least 3N/10. Suppose the
two rows of steps d and e cover at least 14 marks. Since m≤15, there is at
most one exterior mark y. Inside the window the two rows are exactly the
marks on dℤ and eℤ. Call f commensurate here if d∣2f or e∣2f.

1. **Ten commensurate slots.** Each anchor a=d,e admits at most five
   commensurate labels: the positive integer k=2f/a is at most six. If
   a<3N/5, slot k=1 violates the short-step bound. If a≥3N/5,
   there are at most three slots anyway.
2. **A noncommensurate row with at least three hits must have the exterior
   mark and have at most four hits.** Any triple of consecutive hits not
   containing y has two marks on a common lattice, giving a divisor of f
   or 2f. Six hits would give two disjoint triples. With five hits the
   exterior mark must be in the middle. The four other positions 0,1,3,4
   must have alternating anchor colors, since like colors at distance one
   or two give commensurability. Therefore d and e both divide 3f, and
   gcd(d,e) divides f from the adjacent positions 0 and 1.
   After dividing everything by gcd(d,e), if neither normalized anchor
   divides the normalized f then both must be divisible by 3 (split a
   divisor of 3f between the factors 3 and f). This contradicts coprimality.
3. **Four exterior slots.** Any remaining row from step 2 has h=3 or 4
   hits and f≥3N/(h+1)≥3N/5. Its span (h−1)f is at least 3N/2.
   Use the same direction for every row: right if y is in the left half
   of the window, left otherwise. The span ensures y has a neighbor in
   that direction (a last mark on the left, or a first mark on the right,
   would put the opposite endpoint outside the strict window). Therefore
   y+f, or uniformly y−f, is divisible by one of d,e. For either anchor,
   the possible f lie in a single residue class in [3N/5,N]. There are at
   most two slots in that interval, because three would span at least
   twice the anchor, at least 3N/5 > 2N/5.
4. **One short-row exception.** Any row with at most two hits has f=N:
   the full-row bound 3N≤(h+1)f forces it.

Thus q≤10+4+1=15. But then the 14 marks already covered force m=14,
leaving no exterior mark. Step 2 gives q≤10+1=11, a contradiction.

## Remaining shape

At most 13 distinct marks are covered by any pair. In particular, if an
anchor has 10 hits, every other row has at most seven. If a seven-hit row
coexists with a nine- or ten-hit row, it is restricted even further:
write d<e for their steps and d=ag,e=bg with gcd(a,b)=1. The seven-hit row
has the larger step, since its span bound gives e≥3N/8 and nine hits give
d<3N/8. The pair-union cap gives at least three common hits for 9+7,
at least four for 10+7. Successive common hits differ by bd, hence b≤4
for 9+7 and b≤3 for 10+7. Since 1<e/d<5/3, the only surviving ratios
e/d are 3/2 or 4/3 for 9+7, and 3/2 for 10+7.

The pair-union cap alone cannot replace the remaining lower-bound proof.
For example, x=9.5, N=13, d=4 and e=6 give a 10+7 pair with exactly
13 distinct marks; x=9.5, N=9, d=3 and e=4 gives a 9+7 pair with 13.
These are boundary controls for the reduction, not deficient families.
The next obstruction is therefore the **third row**: show that no
deficient family can extend one of these residual anchor shapes, and
treat the regime where all rows have at most seven hits.
