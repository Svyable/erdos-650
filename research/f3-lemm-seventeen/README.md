# Lemm donor: 17 labels / 16 marks

**Unconditional explicit arithmetic counterexample; Lean candidate pending
exact-head verification.** This concerns the open-3N variant, not the original
open-2N Erdős 650 problem. No priority claim or external submission.

## Donor and selection

Marius Lemm, *New Counterexamples for Sums-Differences*, Proc. AMS 143 (2015),
3863–3868, Theorem 2.1, https://arxiv.org/abs/1404.3745v2 .
The seven-point support is
(0,1),(1,1),(1,0),(2,0),(2,-1),(3,-1),(3,-2).
The signed difference is injective. This mathematical data is attributed;
no donor source code or paper text was copied.

Take the two-digit product in radix seven. It has 49 distinct differences.
Select the 17 pairs listed in replay.py. Their three projection sizes,
for 2u, u+v, 2v, are (6,4,6). The subfamily was found by a 0–1 MILP:
one variable per edge, one per projected vertex; selected edges imply
their three vertices are selected; require edge count minus vertex count
at least one; minimize edge count. Solver reported optimality within
this 49-edge donor only. The upper-bound theorem uses only the witness,
not solver correctness or optimality. A separate small heuristic
search for fewer marks did not yield a 15- or 16-label obstruction;
this is not a general exclusion.

## Exact arithmetic

For each selected (u,v), define label a=1706+15*(v-u) and offset
d=870+30*u. Use N=1811 and

    X=10560216278952803440879138996347219778358565593624

For every row, 0<d<=a<=N, a divides X+d, d+2a<3N<=d+3a.
The exact neighborhood in (X,X+3N) therefore consists of X+d,
X+d+a, X+d+2a. The three offset projections are

    870+30*u
    2576+15*(u+v)
    4282+30*v

with exactly 6,4,6 distinct offsets, respectively, in disjoint
strict N-bands. All 17 labels are >N/2. X mod N=911.
The exact union has 16 marks; every one-label deletion admits a
16-label matching (replay.py). This is inclusion-minimal, not necessarily
minimum cardinality among all possible obstructions.

LemmSeventeen.lean imports the repository's canonical Good/f3 definitions
and proves the candidate f3_17_le_16 by the 16-mark injection. No scanning
to X. The independent replay uses exact quotient endpoints, not just
the supplied first multiples. First failure of perfect matching lies
in [14,17], using the verified f3(13)=13 at PR #37 and this witness.

## Uniform asymptotic transfer (written)

Let a finite integer sums-differences donor G have q>1 points with distinct
signed differences, and at most b points in each of its three projections
u, v and u+v. Transform into APs (2u,u+v,2v), shifting the gap by a common
large constant and scaling the coordinates as in the parent CRT lift.
For a k-fold product, use separated signed digits, e.g. a radix exceeding
twice the maximum absolute difference of donor digits (or enlarge to also
separate all projection digits). Distinct differences remain distinct;
there are q^k labels and each projection has at most b^k points.
Select an arbitrary m-subset with k=ceil(log_q m), then apply the parent
CRT transport. This gives

    f3(m) <= 3 b^k <= 3 b m^(log b/log q),    m>=1.

Thus a single finite donor transfers a power bound to EVERY m, not merely
a subsequence. Lemm's theorem supplies a finite rational/integer donor
with log q/log b > 1.77898 (via the type-class/entropy construction and
digit embedding); hence f3(m) = O(m^(1/1.77898)).

The matching lower bound follows from Katz–Tao (1999),
*Bounds on arithmetic projections, and applications to the Kakeya
conjecture*: three projections with size at most n have O(n^(11/6))
distinct differences. If G is an arbitrary Hall neighborhood of s labels
in an actual 3N window, choose three consecutive multiples for every
label except possibly N. Their s-1 distinct positive gaps occur in G.
Taking endpoint and midpoint coordinates gives s-1 <= C |G|^(11/6).
In the Hall defect formula min_s(m-s+|G_s|), split at s=m/2:
s<=m/2 contributes >=m/2 and s>m/2 contributes Omega(m^(6/11)).
Absorb small m in constants. Thus

    Omega(m^(6/11)) <= f3(m) <= O(m^(1/1.77898)).

Exponents 0.5454545... and 0.5621199..., respectively.
The general CRT theorem, product lemma, and Katz–Tao transport are written
arguments, not Lean-certified here. Do not inherit donor proof status.
The finite witness is independent of the asymptotic donor theorem.

## Certification

Pinned Lean 4.33.1 / Mathlib 0df444a. CI must check exact head, nine named
axiom reports standard-only, no admissions or native_decide, independent
Python normal/optimized replay. This branch stacks on PR #43 without
inheriting its status. Draft only.
