# Erdős #650 at length 3N: f₃(9) = 9

**Verdict: the m = 9 case is closed by the written proof below — no
eight-match obstruction exists.  f₃(m) = m for m ≤ 9, and in general
the matching has size at least min(m, √(6m) − 1).**

Labels, exact: this is a **written proof** whose finite arithmetic core
(pair-count threshold, excess case analysis, collapse lemma) is
**Lean-certified** in `F3NineCore.lean` (core-only Lean 4.36.0, exit 0,
`-DwarningAsError=true`, zero sorry, axioms ⊆ {propext, Quot.sound}).
The interval-to-Hall wrapper (multiples counts, selected-pair
distinctness, thirds placement, Hall's theorem) is **not**
Lean-certified.  Novelty is **not established**: van Doorn–Li–Tang
(arXiv:2603.28636) settle 2 ≤ c < 3 with Lean coverage in their §5 and
note Erdős–Selfridge's √(6m) neighbourhood bound at c = 3; whether
f₃(9) = 9 or the argument below appears in the literature is unaudited.
No Palomar submission, no upstream PR.

## Setup

Fix N ≥ 1, A ⊆ {1, …, N}, |A| = m, and a real x ≥ 1.  Let
I = (x, x + 3N), B = I ∩ ℤ, and join a ∈ A to b ∈ B when a ∣ b.
f₃(m) is the largest r such that this bipartite graph always has a
matching of size r.  Since a matching uses distinct elements of A,
f₃(m) ≤ m; we show a perfect matching exists for m ≤ 9.

For S ⊆ A write Γ(S) for its neighbourhood in B, s = |S|, g = |Γ(S)|.
By Hall's theorem it suffices to show g ≥ s for every S; by the
König–Ore formula the matching size is m − max_S (s − g)₊.

## Multiples counts

The first multiple of a in I is at most x + a.  Hence, counting
b, b + a, b + 2a, … while they stay below x + 3N:

| range of a | multiples in I |
|---|---|
| a < N/2 | ≥ 6 |
| a = N/2 | ≥ 5 |
| N/2 < a < 3N/4 | ≥ 4 |
| 3N/4 ≤ a < N | ≥ 3 |
| a = N | ≥ 2 |

## Selected pairs

For each a ∈ S select

- every **adjacent pair** {b, b + a} of consecutive multiples in I
  (gap a ≤ N), and
- if a > N/2, every **outer pair** {b, b + 2a} (gap 2a > N).

**Distinctness.** A selected pair determines its gap.  Gap ≤ N forces
an adjacent pair with a = gap; gap > N forces an outer pair with
a = gap/2.  Within one a the selected pairs are distinct.  So all
selected pairs are distinct unordered pairs from Γ(S), and their
number P satisfies P ≤ C(g, 2).

Write c(a) for the number selected from a: c(a) = (mult(a) − 1) for
a ≤ N/2, and c(a) = 2·mult(a) − 3 for a > N/2.  From the table:

- a ≤ N/2: c(a) ≥ 4, with c(a) ≥ 5 if a < N/2;
- N/2 < a < N: c(a) ≥ 3, with c(a) ≥ 5 unless a is **good**:
  3N/4 ≤ a < N and mult(a) = 3 exactly (then c(a) = 3);
- a = N: c(a) ≥ 1, with c(a) = 3 if mult(a) = 3.

In particular P ≥ 3s − 2, so

  g(g − 1) ≥ 6s − 4.        (1)

**m ≤ 8.** If s ≤ 8 and g ≤ s − 1 then g(g − 1) ≤ (s − 1)(s − 2)
< 6s − 4 (the quadratic s² − 9s + 6 is negative for 1 ≤ s ≤ 8),
contradicting (1).  So g ≥ s for all S, Hall applies, f₃(m) = m.
(Lean: `hall_of_pair_count_le_eight`.)

**General bound.** From (1), g > √(6s) − 1, so the deficiency
s − g < s − √(6s) + 1, which is increasing in s for s ≥ 2; hence
max deficiency over nonempty S is ≤ m − √(6m) + 1, so with the empty
set included the matching size is ≥ min(m, √(6m) − 1) ≥ √(6m) − 2.
This is the claimed √(6m) − O(1) bound, as a matching bound via Hall,
not only a neighbourhood bound.  (The bare √(6m) − 1 form is false
for m = 1, 2, where the matching is m itself.)

## The m = 9 case

Suppose no perfect matching exists.  Some S has g ≤ s − 1.  By the
m ≤ 8 argument s = 9 (so S = A), and by (1) with s = 9, g ≥ 8
(Lean: `obstruction_at_nine`).  Hence **g = 8 exactly** and
P ≤ C(8, 2) = 28.

Let p = #{a ≤ N/2} (small), q = #{N/2 < a < N} (middle),
r = 1 if N ∈ A else 0; p + q + r = 9.  The base selected count is
4p + 3q + r = 27 + p − 2r.  Write E = P − (4p + 3q + r) ≥ 0 for the
excess; P ≤ 28 gives

  E + p ≤ 1 + 2r.           (2)

Every non-good middle element contributes excess c(a) − 3 ≥ 2.
Also at most one small element equals N/2; the others contribute
excess ≥ 1 each.  Case analysis on (2) (Lean: `six_good`,
`p_three_r_one_impossible`; enumerated in `check_f3.py`):

- r = 0, p = 0: q = 9, E ≤ 1, all 9 middle elements good.
- r = 0, p = 1: q = 8, E = 0, all 8 good.
- r = 1, p = 0: q = 8, E ≤ 3, at most 1 non-good, ≥ 7 good.
- r = 1, p = 1: q = 7, E ≤ 2, at most 1 non-good, ≥ 6 good.
- r = 1, p = 2: q = 6, E ≤ 1, all 6 good (the small element below
  N/2 already spends the excess).
- r = 1, p = 3: impossible — two small elements below N/2 give
  E ≥ 2, contradicting (2).
- p ≥ 4: contradicts (2) directly.

So **at least 6 good elements** exist.

## Good triples and thirds

Split I into thirds I₁ = (x, x + N], I₂ = (x + N, x + 2N],
I₃ = (x + 2N, x + 3N), with Γ-counts ℓ, μ, ρ; ℓ + μ + ρ = g = 8.

A good a has exactly 3 multiples b < b + a < b + 2a in I, with
b ≤ x + a (first multiple), b + 3a ≥ x + 3N (next multiple outside).
Since 3N/4 ≤ a < N:

- b ≤ x + a < x + N, so b ∈ I₁;
- b + a ≥ x + 3N − 2a > x + N and b + a ≤ x + 2a < x + 2N, so
  b + a ∈ I₂;
- b + 2a ≥ x + 3N − a > x + 2N, so b + 2a ∈ I₃.

Each good element gives a triple (one point per third) with
y − x = z − y = a, and distinct good elements give distinct triples.
A triple is determined by any two of its coordinates, so the number
t of good triples satisfies t ≤ min(ℓμ, μρ, ℓρ).  With t ≥ 6 and
ℓ + μ + ρ = 8, the pairwise products are all ≥ 6, forcing
(ℓ, μ, ρ) to be a permutation of (2, 3, 3) and t = 6, with equality
for the two pair-types involving the count-2 third
(enumerated in `check_f3.py`).

**Collapse.** In each permutation case, every pair from two thirds
occurs in a good triple, so the third coordinate takes the values
2y − x over a 2-set and a 3-set (or 3-set and 2-set).  But
{2y − x} always has at least 4 distinct values: e.g. for
x₁ < x₂, y₁ < y₂ < y₃, the values 2y₁ − x₂ < {2y₁ − x₁, 2y₂ − x₂}
< 2y₃ − x₁ give 4 distinct values unless 2y₁ − x₁ = 2y₂ − x₂, in
which case 2y₃ − x₂ is a fourth value strictly between them
(Lean: `collapse_2_3`, `collapse_3_2`).  The third coordinate would
need 4 distinct points in a third containing at most 3.  Contradiction.

Hence no Hall obstruction exists at m = 9: **f₃(9) = 9**.  ∎

## Verification

- `F3NineCore.lean` — core-only Lean 4.36.0, exit 0,
  `-DwarningAsError=true`, zero sorry, axioms ⊆ {propext, Quot.sound}
  (boundary/falsifier controls axiom-free).  Certifies the pair-count
  threshold, the excess case analysis, and the collapse lemma only.
- `check_f3.py` — exact finite computation, passes under `python3`
  and `python3 -O`: multiples-count bounds (159,192 cases),
  selected-pair distinctness (20,000 configurations), thirds-count
  enumeration, collapse lemma exhaustive on small integers
  (44,616 cases), excess case enumeration, a c = 2 negative control
  (van Doorn–Li–Tang grid, |Γ| = 6 < 9, so the checker does see
  imperfect matchings), matching search (454,736 configurations,
  exhaustive for N ≤ 18 with a > N/3 and t < 400, random beyond;
  all perfect for m ≤ 9), and the #1005 check below.
- Independent maximum-matching replay in the search above is Kuhn's
  algorithm against the neighbourhood-size obstruction criterion
  (|Γ(A)| ≥ 9 in the exhaustive range); the two criteria agree that
  no obstruction was found.  Finite search is not the proof.

## Erdős #1005 note (free-variant lane)

Credit correction: the exact formula is **Wang–Xie–Zhao,
Theorem 1.3** (arXiv:2608.15681), not Zhao alone: with
U(n) = m+1 / m+2 / m+4 for n = 4m + 0 / 1,2 / 3,
f(n) = U(n) − 2 for n ∈ {15, 27}, U(n) − 1 for
n ∈ {7, 9, 11, 15, 19, 23, 25, 27, 31, 35, 39, 49, 51, 63, 91}
minus {15, 27}, and U(n) otherwise.  `check_f3.py` reproduces all
15 exceptions through n = 160 with two independently generated Farey
lists (sorted reduced fractions; Stern–Brocot mediants), agreeing
exactly, and f(n) matching the formula for every 4 ≤ n ≤ 160.
That is finite verification only — not a duplicate clearance against
Palomar (no exact-formula match was found in the recent index; that
is a search negative, not a registry-wide proof) and not a
certification of the all-n proof.  For the free-variant lane #1005
remains first; the 2N equality and 2 ≤ c < 3 extension for #650
already have Lean coverage in van Doorn–Li–Tang §5 and should not be
re-ported.

## Next flip

f₃(10): either extend the excess/thirds argument (counts sum to 9,
so t = 7 good triples is not excluded by products alone) or exhibit
an explicit ten-element obstruction with |Γ(A)| = 9.  The general
exact value of f₃(m) for m ≥ 10 is open here; the min(m, √(6m) − 1) lower
bound and trivial f₃(m) ≤ m are what this note certifies in writing.
