# Open-3N: three projections and CRT transport

**Status: explicit unconditional written/computational disproof of Good 33 33;
Lean candidate, exact-head CI required.** No priority claim, no Palomar or
upstream submission. This is the 3N variant, not the solved 2N problem.

## Exact witness

Use P = {0,1,2}^3 union ({3} x {0,1} x {0,1,2}), 33 parameter triples.
For (i,j,k) in P set a = 42450+i+36j+3240k and d = 19809-i-72j.
Take N=49004 and

    X=106032386675329929738336040852730773977507993345265620828488720339148729517363984363206319023635113724415998708992393118624236012722441

For each row a divides X+d, 0<d<=a, d+2a<3N<=d+3a.
Consequently precisely three multiples occur in the strict window:
X+d, X+d+a, X+d+2a. The three offset projections are

    19809-i-72j
    19809+42450-36j+3240k
    19809+2*42450+i+6480k.

They forget k, i, j respectively; their sizes are 11, 9, 12.
They occupy disjoint strict N-bands. Thus 33 labels have exactly 32 marks.
The origin is regular (X mod N = 29341), every label is larger than N/2,
and each has exactly three multiples. Every single-label deletion admits
a matching of size 32 (independent exact augmenting-path replay), so this
is an inclusion-minimal Hall obstruction. This falsifies unconditional
deficiency inheritance and any global bound middle<=7, even for minimal
regular obstructions. It does NOT falsify a middle<=7 claim restricted
to aligned origins.

## Universal AP-to-divisibility transport (written proof)

Let a finite family of 3-APs (p_i,p_i+d_i,p_i+2d_i) have distinct positive
integer gaps d_i. Write D for a positive common multiple of all nonzero
pairwise gap differences (D=1 for a singleton). Choose M congruent to 1
mod D, sufficiently large, and set a_i=M+D*d_i, N=max a_i.
These labels are pairwise coprime: a common prime divisor divides
D*(d_i-d_j), hence divides D, yet a_i is 1 modulo that prime.
Choose an integer E such that for every i

    q_i=E+D*p_i > 0
    q_i >= 3D*(max d_i-d_i).

Increasing M along 1 mod D guarantees q_i<=a_i and q_i+2a_i<3N
simultaneously; the second condition above ensures q_i+3a_i>=3N.
Ordinary CRT produces X>=1 with X=-q_i mod a_i simultaneously (shift by
the product if necessary). Each label has exactly the three multiples
X+q_i+t*a_i, t=0,1,2. They have offset

    E+t*M+D*(p_i+t*d_i).

For sufficiently large M all three index classes occupy disjoint strict
N-bands: t=0 is immediate; for t=1,2 the lower band inequality follows
from q_i>=3D*(dmax-d_i) and q_i>0; the upper inequality follows as M grows.
Thus the exact mark count is the sum of the three projection cardinalities.
This discharges gcd compatibility for *arbitrary* integer AP geometry,
not only the 33-label instance.

In particular a cubic grid with coordinates i,j,k in [0,h-1] can use
d_i=i+B*j+B^2*k+1 and p_i=-i-2B*j for B>h, giving h^3 distinct gaps and
at most 3h^2 marks (the constant 1 does not change projection sizes).
For every m>=1 restrict the ceil(m^(1/3)) grid to m labels before transport.
Hence f3(m)<=3*ceil(m^(1/3))^2. This is a written theorem, not yet Lean.

## Stronger bridge: Erdős 1097 / arithmetic Kakeya

Let K(m) be the minimum number of integers supporting 3-APs with at least
m distinct positive gaps, with K(0)=0. The preceding transport yields
f3(m)<=3K(m). Conversely every subset S of s labels in any open-3N window
has three consecutive multiples per label except possibly the maximum
label N (if it divides the endpoint). Thus its neighborhood supports at
least s-1 distinct positive gaps. For real endpoints the same assertion
holds directly. The Hall defect formula gives

    f3(m) >= min_{0<=s<=m} (m-s+K(max(0,s-1))).

Adding disjoint fresh 3-APs yields K(m)<=K(s-1)+3(m-s+1) for s>=1, and
K(m)<=3m for s=0. Therefore

    (K(m)-3)/3 <= f3(m) <= 3K(m).

The asymptotic orders agree (up to constants and a harmless additive 1).
This is a written reduction: the conjectural exact exponent is not proved.
Erdos 1097 gives a concrete donor, including known sums-differences bounds
and better-than-cubic constructions. A finite donor pattern can also
be tensorized via sufficiently separated integer digits to preserve
distinct gaps. Do not import the donor's proof status.

Prior art: van Doorn–Li–Tang, arXiv:2603.28636v1, introduction and Remark 3.3
(2<=c<3, not c=3); Erdős Problem 1097 and Katz–Tao sums-differences.
See https://arxiv.org/html/2603.28636v1 and
https://www.erdosproblems.com/1097 . No exhaustive priority audit.

## Certification boundary

ThreeProjections.lean imports the repository's actual Erdos650Three.Good
and f3 from F3Nine. It checks only finite row data in the kernel, proves
exhaustion symbolically, and injects a hypothetical matching into the
32-offset finset. No scan up to X. Named theorem f3_33_le_32.
replay.py independently derives each neighborhood by quotient endpoints
and verifies all 33 deletion matchings. The universal CRT and K(m)
theorems above remain written; do not call them Lean-certified.
The dedicated workflow must pass on the exact head before any PURE label.
