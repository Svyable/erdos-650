# Extremal reflection and near-saturation: the regular twelve-label frontier

## Status

Unconditional finite geometry in Lean, **not yet a proof of f3(12)=12**.
This is a new bridge on top of the mathematical frontier certified in PR #14
(parent d4de73bb9e1901a22ffdda30ab55865235fc8603). PR #17 independently uses a crossed-row AP capacity bound;
the present argument instead couples consecutive-multiple cut maps through
reflected outer extrema, and proves impossibility of all five regular residual
profiles under explicit Geometry hypotheses. We do not assert exclusive
historical priority or transfer another PR's proof status.

Pinned Lean 4.35.0-rc2; Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
The isolated research project leaves the parent's toolchain and definitions
unchanged. The exact Extremal.lean source (blob
1f546b9e66a5b94ed17481e04ce0dda01657d147) compiled locally with fatal
warnings and exit 0 on the pinned toolchain. All 17 printed reports contain
only propext, Classical.choice and Quot.sound. No admissions or custom
axioms. This is source-specific evidence, not a clean committed-head
checkout or hosted CI result. The exact-head workflow is included.

## Geometry and theorems

L,M,R are ordered finite sets of integers, with E subset L×M and F subset
M×R. Edges have unique differences within each cut. For (w,t) in E its
successor 2t-w is in G=L∪M∪R; if in R it yields (t,2t-w) in F.
Dually (t,z) in F supplies predecessor 2t-z in G and if in L yields the
first-cut edge. These are stated as Geometry fields, not assumed facts about
an arbitrary graph.

- strip_capacity: |E| ≤ (l−1)(m−1)+row(E,x)+col(E,y).
  Equality forces the off-strip rectangle full and the corner absent.
- low_row_image, high_col_image: an edge at min M/max M reflects into
  an outer row whose entire successor/predecessor image fits in the
  opposite third.
- saturated_left_capacity: E=L×M and m≥r imply
  |F| ≤ (m−1)(r−1)+1+[m=r]. The dual saturated_right_capacity holds
  for F=M×R and m≥l.
- asymmetric_twelve_impossible: excludes (2,6,3), (3,4,4), (3,6,2),
  (4,4,3) when both cut maps have twelve edges.
- balanced_twelve_impossible: excludes (3,5,3) under the same Geometry.
  This is the new near-saturation mechanism, not a full-rectangle assumption.

## Balanced case

Write a=min M, e=max M, ell=min L, rho=max R. Two distinct F-edges
at a would reflect to two distinct E rows, each of degree ≤3; the last row
can have at most five edges. This gives |E|≤11, contrary to 12.
Dually at e the E column has at most one edge. The strip bound and
midpoint bound now force both extremal degrees to equal one, both outer
distinguished rows to have exactly three edges, and both off-strip rectangles
to be complete. In particular (ell,e) is absent.

Let (a,z) be the unique F-edge at a. Its reflected predecessor must be ell:
otherwise the full off-strip E rectangle gives that row four edges, which
cannot fit in R of size three. Its three successor images fill R; z=min R.
Dually the sole E-edge at e has first coordinate w=max L. Let v be the other
element of L minus ell, so ell<v<w. Both (v,a) and (w,a) occur in E.
Their successors 2a-w<2a-v lie in M because they are larger than a and
smaller than min R. The smaller is strictly below e; the bigger may equal e,
in which case (w,e) is the sole edge at e. Thus the crossed edges
(v,2a-w) and (w,2a-v) both belong to E. They have equal gap despite v≠w.
The theorem closes without a computational or analytic premise.

## Missing bridges (written, not Lean yet)

For actual S subset [1,N], |S|=12, a Hall-deficient neighborhood in (k,k+3N)
has eleven points by the certified eleven case. Split it into L=(k,k+N],
M=(k+N,k+2N], R=(k+2N,k+3N), always intersected with the actual neighborhood.
When N is absent or N does not divide k, both cut maps are full 12-label
injections by difference; consecutive multiples supply exactly the Geometry
fields (including forward/backward cross-cut transport). The earlier
product and midpoint capacities leave the five listed profiles. All five
are excluded by the new Lean geometry. The actual-window-to-Geometry
adapter and canonical Hall/real-window integration remain to be formalized
and rebuilt together; no canonical f3(12) declaration is claimed here.

Aligned endpoint proof plan, with the exact exceptional case preserved:
N in S and N|k. Let p=k+N and q=k+2N. Remove N and both anchor points from
the cut rectangles (not from the overall neighborhood); let L0=L-{p},
M0=M-{q}. At the first cut each of the remaining eleven labels uses
(L0∪{p})×M0, while at the second cut, using the strict-left convention,
each uses M0×(R∪{q}). The boundary rows at p and q contain at most l−1
and r edges, respectively, by their distinct reflected predecessor or
successor points. For the edges excluding anchors, ell=min L0 and
rho=max R remain the true extremes; their distinguished rows have combined
capacity at most |M0|+1. Counting other rows gives
2(s−1) ≤ (l+r−2)m+2. This kills (3,6,2): 22≤20 is impossible.
For (4,4,3), equality in that bound forces three anchor-row edges at p.
Their three reflected predecessors fill L0. Each unordered pair of those
three successors forces at least one absent crossed edge in L0×M0, by
equal gaps. The three missing-edge pairs are disjoint, leaving at most six
of nine off-anchor edges. But eleven non-N labels and only three anchor
edges require eight off-anchor edges. Contradiction.

This aligned argument is a written proof candidate. It requires precise
strict-left cut transport, distinct-gap missing-edge accounting, and
the full actual Hall adapter. The abstract geometry theorem alone does
not settle the twelve-label free variant. The original 2N problem is a
separate problem with prior work. No claim about Erdős #460 follows.

## Controls and reproduction

The independent Python script uses direct divisibility enumeration.
Normal and optimized runs each passed 15,778 exhaustive regular frames
and 1,500 random twelve-label frames. Removing unique gaps admits a
balanced (3,5,3) abstract frame with twelve edges on each side and every
closure/cross-cut transport condition, but only seven distinct gaps per cut.
The aligned endpoint N=2,k=2,a=2 falsifies unrestricted successor closure.

    lake update
    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true Extremal.lean > audit.log
    python3 audit_axioms.py audit.log
    python3 check.py
    python3 -O check.py

No test result enters a universal theorem. AI-assisted research; no external
priority claim, merge, upstream or registry action.
