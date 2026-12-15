# Pure-three exclusion for 14–16 labels

**Written theorem + exact finite Python replay; Lean finite-core candidate
awaiting exact-head CI.** The generic geometry, collision transport and
rank-completeness adapters are not yet composed into a Lean theorem. This
does NOT prove f3(16)=16 or the exact first failure. No priority claim.

## 1. Statement and window adapter

Let E be a finite subset of L x R for finite integer sets L,R. Suppose the
difference y-x is injective on E and all sums x+y lie in a finite set T.
If q=|E| is 14, 15 or 16, then |L|+|T|+|R| >= q.
All coordinate values are arbitrary; there is no bound on their magnitude.

For an integer origin k and positive N, a label 0<a<=N having exactly three
multiples in (k,k+3N) has first offset d=a-(k mod a), with

    0<d<=a<=N,   d+2a<3N<=d+3a.

These imply 0<d<N<d+a<2N<d+2a<3N. Thus its three marks occupy
the three open N-bands. Use endpoint offsets x=d and y=d+2a, with
middle inventory T=2*(middle offsets). Then x+y=2(d+a) and y-x=2a
is injective. The sum of the three inventories is at most the mark count.
Every label has at least three multiples except a=N when N divides k,
in which case exactly two occur at the cuts N,2N. This follows by taking
the first positive offset d<=a and observing d+2a<=3N, with equality
only when a=d=N.

Consequently, using #37's f3(13)=13, if a minimal Hall obstruction of size
q<=16 exists, it must contain a label with at least four multiples in the
window. Indeed q is 14,15,16; if all have exactly three, the theorem
below rules it out. In the aligned exception remove N and its two cut
marks, which no exact-three label touches. There remain q-1 pure-three
labels and at most q-3 marks. If q=14 this contradicts the verified
13-label theorem; otherwise apply the theorem below at q-1. For a real
endpoint use the contained strict integer window at floor(k); a Hall
failure persists and the four multiples found there also lie in the
original real window.

## 2. Collision charge

Write l=|L|, m=|T|, r=|R|, h=lr-q, and assume l<=r by reflection.
Any two coordinates of an AP determine the third, hence
q<=min(lm,mr,lr). Assume l+m+r<=q-1.

Let C be the number of unordered pairs of distinct selected cells with
equal sum. For each such pair ((x,y),(u,v)), cross the columns to obtain
((x,v),(u,y)); these two cells have equal difference. This is an
involution on unordered pairs. They cannot both be selected, since
selected differences are injective.

For each difference d let D_d be its full fiber in L x R, n_d=|D_d|,
and let c_d count the unordered pairs in D_d whose two crossed cells are
in E. Then C=sum c_d, n_d<=l, and D_d contains at most one selected cell.
In particular sum (n_d-1) over nonempty difference fibers is <=h.
Also c_d<=binom(n_d,2) and c_d<=floor(q/2), because the two crossed
cells from each distinct unordered pair in D_d are all distinct.
Thus 2C<=l*h. If the selected sum-fiber sizes are b_s (including zero
fibers on T), the integer inequality b_s(b_s-1)>=2t*b_s-t(t+1)
holds for every nonnegative integer t, since (b_s-t)(b_s-t-1)>=0.
Sum to get 2t*q<=2C+m*t(t+1). In particular

    2t*q <= l*(lr-q)+m*t*(t+1).

The finite arithmetic profile filter uses t=0,...,q and the three
pair capacities. It leaves exactly:

    q=14: (5,3,5)
    q=15: (5,3,6), (5,4,5)
    q=16: (4,4,7), (5,4,6), (5,5,5), (6,3,6).

For fixed q,m the least possible C is attained by balanced sum-fiber
sizes: moving one member from a fiber of size >=b+2 to one of size b
decreases C. This gives respective lower bounds 26; 30,21; 24,24,18,35.

## 3. Overlap of difference-fiber cross sets

Every difference fiber is a strictly increasing matching: ordering its
left coordinates orders its right coordinates identically. For a size-n
fiber D, its full cross set is the product of its row and column sets
minus D itself. It has n(n-1) cells. Its realized cross set X_D is the
union of the two crossed cells of each of its c_D realized pairs,
so |X_D|=2c_D and X_D is contained in E.

Distinct difference fibers are disjoint. If two sizes are n,m' and
their common row and column cardinalities are a,b, each matching has at
least max(0,a+b-size) diagonal cells in the common rectangle, by
inclusion-exclusion. These diagonals are disjoint. Thus

    |X_D intersect X_F| <= a*b - max(0,a+b-n) - max(0,a+b-m').

If n=m'=a=b the ordered matchings have identical rank sets and are the
same matching, which is impossible. Maximizing over a,b gives caps
6 (sizes 4,4), 9 (sizes 5,4), and 12 (sizes 5,5). Therefore
2(c_D+c_F)<=q+cap(n,m'). In particular at q=16 at most one size-four
fiber is saturated (c=6). If a size-five fiber has c=8, no size-four
fiber can have c>=5. If a size-five fiber has c=7, no size-four fiber
can have c=6.

## 4. Full-translate rigidity

A finite integer set A of size n has |A intersect (A+t)|<=n-1 for
nonzero t, with equality only for an n-term AP of step |t|. Proof:
the directed edges a -> a+t form disjoint finite chains, and the
number of components is n minus the number of edges. At equality there
is one chain.

If l=r, at most one full size-l difference fiber exists (the full
translated sets must have the same minima); also at most one full
sum fiber exists, by reflecting the left set.

If l=5,r=6 and two full size-five difference fibers exist, their
translated copies of L lie in R, intersect in at least four elements,
and hence L is a five-term AP. R is their union, a six-term AP with
the same step. Then the entire rectangle has at most ten distinct
differences, contradicting q>=15. The same reasoning applies to
two full size-five sum fibers (using -L), with the same conclusion
about the difference inventory. Thus at most one full size-five
difference fiber may be used in (5,4,6).

## 5. Eliminate the residual profiles

- (5,3,5), q=14: h=11, C>=26. At most one size-five difference fiber,
  contributing <=7 and costing >=4 holes. Others contribute <=2 holes
  per collision in the sense C_other<=2*h_other. If full fiber exists,
  C<=7+2*7=21; otherwise C<=22. Contradiction.
- (5,3,6), q=15: all three sum fibers must have size five. Two full
  sum fibers force at most ten distinct differences by Section 4.
- (5,4,5), q=15: h=10, C>=21. At most one size-five difference fiber,
  so C<=max(20,7+2*6)=20.
- (4,4,7), q=16: h=12, C>=24. All fibers have n<=4, C<=2h, with
  equality only for occupied size-four fibers with c=6. Equality would
  require four such fibers; any two violate the overlap cap 6.
- (5,5,5), q=16: h=9, C>=18. If no size-five difference fiber exists,
  equality in C<=2h requires three saturated size-four fibers, impossible.
  If one size-five fiber exists, it contributes at most 8 and costs >=4
  holes. To reach 18 the remaining <=5 holes must contribute >=10,
  requiring all remaining used holes to come in groups of three with
  c=6, impossible for five holes.
- (6,3,6), q=16: three sum-fiber sizes must be (6,5,5), since at most
  one is full. A full sum s0 forces R=s0-L. A second size-five sum at
  s0+t has |L intersect (L+t)|=5; L must be a six-term AP with step |t|.
  The third sum must use the opposite shift -t (a six-term AP has
  overlap five only at +/- one step). The entire size-five sums are
  selected, and their differences coincide: x in L intersect (L+t)
  gives difference s0+t-2*x, also given at x-t in the opposite sum.
  This contradicts difference injectivity.

### Final profile (5,4,6), q=16

h=14, C>=24. At most one size-five difference fiber exists. If one
exists it costs >=4 holes. If c=8, all remaining size-four fibers have
c<=4, so all remaining groups satisfy c<=3/2*(n-1). Hence C<=8+15=23.
If c=7, no saturated size-four fiber exists; others satisfy
c<=5/3*(n-1), so C<=7+floor(50/3)=23. If c<=6, at most one
saturated size-four fiber can occur, with cost3 and charge6.
The bound is C<=max(6+floor(50/3),12+floor(35/3))=23.
Thus no size-five fiber exists.

If no saturated size-four fiber exists, C<=floor(5*14/3)=23.
So one exists: consume three holes and six collisions. Remaining
11 holes must support >=18 collisions. If a,b,c count remaining
size-four, size-three, size-two fibers respectively, then
3a+2b+c<=11 and 5a+3b+c>=18. Elementary arithmetic forces
a=3,b=1,c=0, with all those charge bounds attained.

Let D0 be the saturated size-four fiber. Its full cross set X0 has
12 cells, all in E. Each of the three other size-four fibers Di
has a realized cross set Xi of size10, with |Xi intersect X0|<=6.
Since |E|=16, equality is forced and E minus X0 (four cells) is
contained in every Xi, hence in every full cross set of Di.
Moreover their full cross sets intersect X0 in exactly six cells
(they contain Xi and have intersection cap six).

Now rank the 5 left and 6 right coordinates. Each size-four fiber is
one of C(5,4)*C(6,4)=75 increasing matchings. For a distinguished
matching and two other pairwise disjoint matchings whose full cross sets
each intersect its cross set in exactly six cells, the common outside
intersection has size at most three. Exhaustively checked by replay.py:
17 unordered triples satisfy the hypotheses, maximum outside size 3.
PureThreeCore.lean supplies a kernel-checkable finite certificate of
the same fact. Since four common outside cells were required, contradiction.

This proves the stated pure-three theorem by finite exhaustive rank
calculation plus the preceding written arguments. No search over
coordinate magnitudes, N, or origin is involved.

## 6. Remaining exact wall

Only mixed-length minimal Hall obstructions (at least one label with
four or more multiples) remain for q=14,15,16. The 17-label Lemm witness
is pure-three and survives, as does a sharp 15-label/15-mark control.
This is a strict subproblem of the full window theorem, not a global
exclusion; the all-three rank bounds must NOT be applied to arbitrary
cut geometry. A useful next bridge is a color-compatible triple
selection or a charge for repeated-band marks of longer menus.

Reproduce:
    python3 research/f3-pure-three-threshold/replay.py
    python3 -O research/f3-pure-three-threshold/replay.py
    elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true research/f3-pure-three-threshold/PureThreeCore.lean

The Python replay passed both modes in the authoring runtime. Lean was
not available locally. Await exact-head core CI before labeling a
finite declaration kernel-certified. No admissions in the candidate.
