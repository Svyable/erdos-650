/-
Erdős 650, open-3N variant — per-mark one-type threaded steps ≤ 2:
the arithmetic core (Lemmas 1–4 of the written proof of 2026-12-23).

Exact label: this file formalizes, in core Lean (no Mathlib), the
divisibility/range argument that excludes three occupied slots
{A, B, C, D} through one outside mark `y` on both edges, plus the
arithmetic/interface cores of reduction claims 1–3 (both-type ≤ 2,
one-type `2g ≥ N`, slot classification/uniqueness) and the counting
composition `threaded_total_le_six`.

Hypotheses are the facts the written proof derives from the
window/mark setup, stated as explicit interface hypotheses at each
theorem: row ranges from hit counts (proved below as `row_ranges`),
neighbours/second hits in the window are marks on the `d`- or
`e`-lattice with the stated row, a three-consecutive-hit block in
the window forces the other outside mark (threaded + one-type), and
PR #174's pair-ledger bounds.  Connecting those interfaces to
#174's `TwoMarks` definitions is NOT done here (#174 is a draft
stacked on `research/f3-book-eight-seam`, not on main), so no f₃
closure is claimed from this file alone.  Open-3N variant only; the
original 2N problem is untouched.
-/

namespace Erdos650PerMark

/-- Row ranges from hit counts.  `h` hits of step `r` in an open
interval of length `3N` give `(h+1) * r ≥ 3N` and `(h-1) * r < 3N`.
For the shapes (8,5), (8,6), (7,6) this yields the unified ranges
used in Lemmas 1–4 (the weakest `e` bound, `4e < 3N`, suffices:
Lemma 2 forces `e = 2d`, and Lemmas 3–4 need only `8d < 3N`). -/
theorem row_ranges {N d e hd he : Int} (_hN : 0 < N)
    (hdh : hd = 7 ∨ hd = 8) (heh : he = 5 ∨ he = 6)
    (hdlo : (hd + 1) * d ≥ 3 * N) (hdhi : (hd - 1) * d < 3 * N)
    (helo : (he + 1) * e ≥ 3 * N) (hehi : (he - 1) * e < 3 * N) :
    N ≤ 3 * d ∧ 2 * d < N ∧ 3 * N ≤ 7 * e ∧ 4 * e < 3 * N := by
  rcases hdh with rfl | rfl <;> rcases heh with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Quotient bound helper: a multiple `k * r` of a positive `r`
lying strictly between `-r` and `2 * r`, and nonzero, equals `r`. -/
theorem multiple_eq_of_between {r t : Int} (hr : 0 < r) (h : r ∣ t)
    (hlo : -r < t) (hhi : t < 2 * r) (hne : t ≠ 0) : t = r := by
  obtain ⟨k, hk⟩ := h
  have hr' : 0 ≤ r := by omega
  have hk1 : k ≤ 1 := by
    by_cases hc : k ≤ 1
    · exact hc
    · exfalso
      have : r * 2 ≤ r * k :=
        Int.mul_le_mul_of_nonneg_left (by omega) hr'
      omega
  have hk0 : 0 ≤ k := by
    by_cases hc : 0 ≤ k
    · exact hc
    · exfalso
      have : r * k ≤ r * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hr'
      omega
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega

/-- Lemma 1 (same-e pair D+A impossible, all shapes).
Left edge: D is an edge step `gE` with `e ∣ y + gE` and second hit
`d ∣ y + 2 * gE`; A is an interior step `gA` with `e ∣ y + gA` and
second hit `d ∣ y + 2 * gA`.  Hence `e ∣ gE - gA` and
`d ∣ 2 * (gE - gA)`, which are the hypotheses used here. -/
theorem same_e_pair_impossible {N d e gE gA : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (hElo : 3 * N ≤ 4 * gE) (hEhi : gE < N)
    (hAlo : N ≤ 2 * gA) (hAhi : gA < N) (hne : gE ≠ gA)
    (h1 : e ∣ (gE - gA)) (h2 : d ∣ 2 * (gE - gA)) : False := by
  have he : 0 < e := by omega
  have hd : 0 < d := by omega
  -- `gE - gA ∈ (-N/4, N/2)`, a nonzero multiple of `e ≥ 3N/7`,
  -- so `gE - gA = e` and in particular `e < N/2`.
  have hdiff : gE - gA = e := by
    apply multiple_eq_of_between he h1 _ _ (by omega)
    · -- -e < gE - gA: 4 * (gE - gA) > -N and 7e ≥ 3N give 4e > N.
      omega
    · -- gE - gA < 2e: gE - gA < N/2 and 7e ≥ 3N give N ≤ 2e + ... ;
      -- in integers: 2 * (gE - gA) < N ≤ ... < 4e since 7e ≥ 3N > 0
      -- implies 4e > N (as 12e ≥ ... ).  omega closes the linear goal.
      omega
  have hehalf : 2 * e < N := by omega
  -- Second hits give `d ∣ 2e`; write `2e = q * d`.
  have hdvd : d ∣ 2 * e := by
    have heq : 2 * (gE - gA) = 2 * e := by omega
    rw [← heq]
    exact h2
  obtain ⟨q, hq⟩ := hdvd
  have hd' : 0 ≤ d := by omega
  have hq1 : 1 ≤ q := by
    by_cases hc : 1 ≤ q
    · exact hc
    · exfalso
      have : d * q ≤ d * 0 :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd'
      omega
  have hq2 : q ≤ 2 := by
    by_cases hc : q ≤ 2
    · exact hc
    · exfalso
      have : d * 3 ≤ d * q :=
        Int.mul_le_mul_of_nonneg_left (by omega) hd'
      omega
  -- q = 1: d = 2e ≥ 6N/7, against d < N/2.  q = 2: d = e, excluded.
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;> omega

/-- Lemma 2 (same-d pair C+B forces `e = 2d`).
Left edge: C is an edge step `gC` with `d ∣ y + gC` and second hit
`e ∣ y + 2 * gC`; B is an interior step `gB` with `d ∣ y + gB` and
second hit `e ∣ y + 2 * gB`.  Hence `d ∣ gC - gB` and
`e ∣ 2 * (gC - gB)`.  Conclusion: `gC = gB + d` and `e = 2 * d`
(which, with `4e < 3N`, gives `8d < 3N`, i.e. `d < 3N/8`; in the
written proof this also excludes shapes (8,6) and (7,6)). -/
theorem same_d_pair_forces {N d e gC gB : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (hClo : 3 * N ≤ 4 * gC) (hChi : gC < N)
    (hBlo : N ≤ 2 * gB) (hBhi : gB < N) (hne : gC ≠ gB)
    (h1 : d ∣ (gC - gB)) (h2 : e ∣ 2 * (gC - gB)) :
    gC = gB + d ∧ e = 2 * d := by
  have he : 0 < e := by omega
  have hd : 0 < d := by omega
  have hdiff : gC - gB = d := by
    apply multiple_eq_of_between hd h1 _ _ (by omega)
    · omega
    · omega
  have hdvd : e ∣ 2 * d := by
    have heq : 2 * (gC - gB) = 2 * d := by omega
    rw [← heq]
    exact h2
  obtain ⟨q, hq⟩ := hdvd
  have he' : 0 ≤ e := by omega
  have hq1 : 1 ≤ q := by
    by_cases hc : 1 ≤ q
    · exact hc
    · exfalso
      have : e * q ≤ e * 0 :=
        Int.mul_le_mul_of_nonneg_left (by omega) he'
      omega
  have hq2 : q ≤ 2 := by
    by_cases hc : q ≤ 2
    · exact hc
    · exfalso
      have : e * 3 ≤ e * q :=
        Int.mul_le_mul_of_nonneg_left (by omega) he'
      omega
  constructor
  · omega
  · -- q = 1: e = 2d.  q = 2: d = e, excluded.
    rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;> omega

/-- Lemma 3 (A+B+C impossible).  By Lemma 2, `e = 2d`.  A gives
`d ∣ y - gA`; B gives `e ∣ y - gB`, hence `d ∣ y - gB`, and
`e ∣ y + gA` with `e ∣ y - gB` gives `2d ∣ gA + gB`, in particular
`d ∣ gA + gB`.  The hypotheses used here are `d ∣ gA - gB` and
`d ∣ gA + gB`; adding gives `d ∣ 2 * gA`, excluded for threaded
steps. -/
theorem abc_impossible {d gA gB : Int}
    (h1 : d ∣ (gA - gB)) (h2 : d ∣ (gA + gB))
    (hthread : ¬ d ∣ 2 * gA) : False := by
  apply hthread
  have h := Int.dvd_add h1 h2
  have heq : (gA - gB) + (gA + gB) = 2 * gA := by omega
  rw [heq] at h
  exact h

/-- Lemma 4 (C+D+B impossible).  By Lemma 2, `e = 2d` and
`gC = gB + d`, with `8d < 3N` from `4e < 3N`.  D gives `e ∣ y + gD`
and B gives `e ∣ y - gB`, so `e ∣ gD + gB`; C's second hit
`e ∣ y + 2 * gC` with `e ∣ y + gD` gives `e ∣ 2 * gC - gD`.
Range forcing gives `gD + gB = 4d` and `2 * gC - gD = 2d`, hence
`3 * gB = 4 * d < 3N/2`, contradicting `gB ≥ N/2`. -/
theorem cdb_impossible {N d e gB gC gD : Int} (_hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hehi : 4 * e < 3 * N) (he2d : e = 2 * d)
    (hgC : gC = gB + d)
    (hBlo : N ≤ 2 * gB) (_hBhi : gB < N)
    (hClo : 3 * N ≤ 4 * gC) (hChi : gC < N)
    (hDlo : 3 * N ≤ 4 * gD) (hDhi : gD < N)
    (h1 : e ∣ (gD + gB)) (h2 : e ∣ (2 * gC - gD)) : False := by
  have hd : 0 < d := by omega
  have hd' : 0 ≤ d := by omega
  -- `gD + gB ∈ [5N/4, 2N)` is a multiple of `e = 2d`, so it is `4d`.
  obtain ⟨q, hq⟩ := h1
  have hsum : gD + gB = 4 * d := by
    have hq2 : q = 2 := by
      by_cases hc : q = 2
      · exact hc
      · exfalso
        rcases (by omega : q ≤ 1 ∨ 3 ≤ q) with hle | hge
        · have : e * q ≤ e * 1 :=
            Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
        · have : e * 3 ≤ e * q :=
            Int.mul_le_mul_of_nonneg_left hge (by omega)
          omega
    rw [hq2] at hq
    omega
  -- `2 * gC - gD ∈ (N/2, 5N/4)` is a multiple of `e = 2d`, so `2d`.
  obtain ⟨r, hr⟩ := h2
  have hdiff : 2 * gC - gD = 2 * d := by
    have hr1 : r = 1 := by
      by_cases hc : r = 1
      · exact hc
      · exfalso
        rcases (by omega : r ≤ 0 ∨ 2 ≤ r) with hle | hge
        · have : e * r ≤ e * 0 :=
            Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
        · have : e * 2 ≤ e * r :=
            Int.mul_le_mul_of_nonneg_left hge (by omega)
          omega
    rw [hr1] at hr
    omega
  -- Hence `gD = 2 * gB` and `3 * gB = 4 * d`, against `8d < 3N ≤ 6 * gB`.
  omega

/-- The four left-edge triples, assembled.  Every 3-subset of
{A, B, C, D} contains a same-inward edge+interior pair
(A+B+D ⊃ D+A, C+D+A ⊃ D+A, A+B+C ⊃ C+B, C+D+B ⊃ C+B);
this theorem records the two triples killed outright by Lemma 1.
The remaining two are `abc_impossible` / `cdb_impossible` after
Lemma 2 (`same_d_pair_forces`).  Together: at most two of the four
slots are occupied through one mark (left-edge case), i.e.
per-mark one-type threaded steps ≤ 2, modulo the reduction's
slot classification. -/
theorem abd_acd_impossible {N d e gE gA : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (hElo : 3 * N ≤ 4 * gE) (hEhi : gE < N)
    (hAlo : N ≤ 2 * gA) (hAhi : gA < N) (hne : gE ≠ gA)
    (h1 : e ∣ (gE - gA)) (h2 : d ∣ 2 * (gE - gA)) : False :=
  same_e_pair_impossible hN hdlo hdhi helo hde hElo hEhi hAlo hAhi
    hne h1 h2

/-! ## Reduction claims 1–3 and the right-edge mirror (2026-12-23)

The theorems below formalize the arithmetic/interface cores of the
reduction's claims 1–3 (both-type ≤ 2, one-type `2g ≥ N`, slot
classification/uniqueness), assemble all four occupied-slot triples
on both edges from slot divisibilities (including second hits), and
compose the counting bound `threaded_total_le_six`.

Interface hypotheses, stated explicitly at each theorem, are exactly
the facts the written proof reads off the window/mark setup:
a block of three consecutive hits inside the window forces the other
outside mark to be divisible by `g` (threaded + one-type), neighbours
and second hits in the window are marks on the `d`- or `e`-lattice
with the stated row, and the pair-ledger bounds `|S| ≤ 9 + |T|`
resp. `|S| ≤ 8 + |T|` from PR #174.  Connecting those interfaces to
#174's `TwoMarks` definitions (still a draft stacked on
`research/f3-book-eight-seam`, not on main) is NOT done here, so no
f₃ closure is claimed from this file alone.  Open-3N only. -/

/-- Divisibility helper (core Lean has `Int.dvd_add` but no `dvd_sub`). -/
theorem dvd_sub_int {r a b : Int} (h1 : r ∣ a) (h2 : r ∣ b) :
    r ∣ a - b := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  exact ⟨u - v, by rw [hu, hv, Int.mul_sub]⟩

/-- Divisibility helper: negation. -/
theorem dvd_neg_int {r a : Int} (h : r ∣ a) : r ∣ -a := by
  obtain ⟨u, hu⟩ := h
  exact ⟨-u, by rw [hu, Int.mul_neg]⟩

/-- If `2d ∣ t` then `d ∣ t` (used when Lemma 2 forces `e = 2d`). -/
theorem dvd_of_two_mul_dvd {d t : Int} (h : (2 * d) ∣ t) : d ∣ t := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k, by rw [hk, Int.mul_assoc, Int.mul_left_comm]⟩

/-- A nonzero multiple of `r > 0` strictly between `-2r` and `2r`
equals `r` or `-r`. -/
theorem multiple_eq_or_neg {r t : Int} (hr : 0 < r) (h : r ∣ t)
    (hlo : -2 * r < t) (hhi : t < 2 * r) (hne : t ≠ 0) :
    t = r ∨ t = -r := by
  rcases (by omega : 0 < t ∨ t < 0) with hpos | hneg
  · exact Or.inl (multiple_eq_of_between hr h (by omega) hhi hne)
  · have h' : -t = r := by
      apply multiple_eq_of_between hr (dvd_neg_int h) _ _ (by omega)
      · omega
      · omega
    exact Or.inr (by omega)

/-- A multiple of `r > 0` strictly between `-r` and `r` is zero. -/
theorem eq_zero_of_dvd_between {r t : Int} (hr : 0 < r) (h : r ∣ t)
    (hlo : -r < t) (hhi : t < r) : t = 0 := by
  by_cases hc : t = 0
  · exact hc
  · rcases multiple_eq_or_neg hr h (by omega) (by omega) hc with h1 | h1 <;>
      omega

/-! ### Claim 1: both-type steps ≤ 2 -/

/-- Claim 1, geometric step: a both-type step `g` with
`Δ = y₂ - y₁ = k * g` and `k ≥ 4` puts the three consecutive hits
`y₁+g, y₁+2g, y₁+3g` strictly between `y₁` and `y₂`, so none is an
outside mark — the interface hypothesis `hthread` is the threaded
condition applied to that triple.  Hence `k ≤ 3`. -/
theorem both_type_k_le_three {y1 y2 g k : Int} (hg : 0 < g)
    (hΔ : y2 - y1 = k * g)
    (hthread : y1 < y1 + g ∧ y1 + 3 * g < y2 → False) : k ≤ 3 := by
  by_cases hc : k ≤ 3
  · exact hc
  · exfalso
    apply hthread
    have h4 : 4 * g ≤ k * g :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- Claim 1: no three distinct both-type steps.  Each both-type step
has `Δ = kᵢ * gᵢ` with `kᵢ ∈ {1, 2, 3}` (claim 1 geometric step plus
`Δ > 0`), `gᵢ < N` and `N ≤ 3 * gᵢ` (threaded steps are `< N` and
`≥ N/3`).  Two steps with the same `k` are equal; `k = 1` and
`k = 3` cannot coexist since they give `Δ < N` and `Δ ≥ N`.  So
both-type steps number at most two. -/
theorem both_type_no_three {N Δ g1 g2 g3 k1 k2 k3 : Int}
    (hk1 : k1 = 1 ∨ k1 = 2 ∨ k1 = 3)
    (hk2 : k2 = 1 ∨ k2 = 2 ∨ k2 = 3)
    (hk3 : k3 = 1 ∨ k3 = 2 ∨ k3 = 3)
    (h1 : k1 * g1 = Δ) (h2 : k2 * g2 = Δ) (h3 : k3 * g3 = Δ)
    (hg1 : g1 < N) (hg2 : g2 < N) (hg3 : g3 < N)
    (h31 : N ≤ 3 * g1) (h32 : N ≤ 3 * g2) (h33 : N ≤ 3 * g3)
    (hne12 : g1 ≠ g2) (hne13 : g1 ≠ g3) (hne23 : g2 ≠ g3) : False := by
  rcases hk1 with rfl | rfl | rfl <;>
    rcases hk2 with rfl | rfl | rfl <;>
    rcases hk3 with rfl | rfl | rfl <;> omega

/-! ### Claim 2: one-type steps satisfy `2g ≥ N` -/

/-- Claim 2: a one-type step through `y` in the window `(x, x+3N)`
has `N ≤ 2 * g`.  If `2g < N`, one of the blocks
`{y+g, y+2g, y+3g}`, `{y-3g, y-2g, y-g}` lies in the window (the
dichotomy proved here); the interface hypothesis `hthread` is
threaded + one-type applied to that block (three consecutive hits
avoiding `y` would force the other outside mark divisible by `g`). -/
theorem one_type_large {N x y g : Int}
    (_hy1 : x < y) (_hy2 : y < x + 3 * N)
    (hthread : (y + 3 * g < x + 3 * N) ∨ (x < y - 3 * g) → False) :
    N ≤ 2 * g := by
  by_cases hc : N ≤ 2 * g
  · exact hc
  · exfalso
    apply hthread
    by_cases hcase : y + 3 * g < x + 3 * N
    · exact Or.inl hcase
    · exact Or.inr (by omega)

/-- Edge steps are large, left edge: if `y` is the first hit
(`y - g ≤ x`) and `4g < 3N`, then `y+g, y+2g, y+3g` lie in the
window; `hthread` is threaded + one-type on that block.  Hence
`3N ≤ 4g`, i.e. `g ∈ [3N/4, N)`. -/
theorem edge_large_left {N x y g : Int} (_hgN : g < N)
    (hedge : y - g ≤ x)
    (hthread : y + 3 * g < x + 3 * N → False) : 3 * N ≤ 4 * g := by
  by_cases hc : 3 * N ≤ 4 * g
  · exact hc
  · exfalso
    exact hthread (by omega)

/-- Edge steps are large, right edge (mirror of `edge_large_left`). -/
theorem edge_large_right {N x y g : Int} (_hgN : g < N)
    (hedge : x + 3 * N ≤ y + g)
    (hthread : x < y - 3 * g → False) : 3 * N ≤ 4 * g := by
  by_cases hc : 3 * N ≤ 4 * g
  · exact hc
  · exfalso
    exact hthread (by omega)

/-! ### Claim 3: slot classification and uniqueness -/

/-- Claim 3, classification: a one-type step `g` through `y`
(`N ≤ 2g` by claim 2, `g < N`, `d ∤ 2g`, `e ∤ 2g`) occupies exactly
one of the slots A (`d ∣ y-g`, `e ∣ y+g`), B (`e ∣ y-g`, `d ∣ y+g`),
left-edge C/D (`y-g ≤ x`, `3N ≤ 4g`, inward neighbour on the `d`-
resp. `e`-lattice), or right-edge C/D (mirror).  Interface
hypotheses: neighbours in the window are marks on the `d`- or
`e`-lattice (`hmarkL`, `hmarkR`); edge steps satisfy `3N ≤ 4g`
(`hedgeL`, `hedgeR`, from `edge_large_left/right`).  Both neighbours
outside is impossible since it gives `3N ≤ 2g < 2N`; both neighbours
on one lattice gives `d ∣ 2g` resp. `e ∣ 2g`, excluded. -/
theorem slot_classification {N x y d e g : Int} (_hN : 0 < N)
    (_hy1 : x < y) (_hy2 : y < x + 3 * N)
    (hgN : g < N) (hg2 : N ≤ 2 * g)
    (hd2 : ¬ d ∣ 2 * g) (he2 : ¬ e ∣ 2 * g)
    (hmarkL : x < y - g → d ∣ (y - g) ∨ e ∣ (y - g))
    (hmarkR : y + g < x + 3 * N → d ∣ (y + g) ∨ e ∣ (y + g))
    (hedgeL : y - g ≤ x → 3 * N ≤ 4 * g)
    (hedgeR : x + 3 * N ≤ y + g → 3 * N ≤ 4 * g) :
    (d ∣ (y - g) ∧ e ∣ (y + g)) ∨ (e ∣ (y - g) ∧ d ∣ (y + g)) ∨
    (y - g ≤ x ∧ 3 * N ≤ 4 * g ∧ (d ∣ (y + g) ∨ e ∣ (y + g))) ∨
    (x + 3 * N ≤ y + g ∧ 3 * N ≤ 4 * g ∧
      (d ∣ (y - g) ∨ e ∣ (y - g))) := by
  by_cases hL : x < y - g
  · by_cases hR : y + g < x + 3 * N
    · -- Interior: slots A/B.
      rcases hmarkL hL with hdL | heL <;> rcases hmarkR hR with hdR | heR
      · exfalso
        apply hd2
        have h := dvd_sub_int hdR hdL
        have heq : (y + g) - (y - g) = 2 * g := by omega
        rwa [heq] at h
      · exact Or.inl ⟨hdL, heR⟩
      · exact Or.inr (Or.inl ⟨heL, hdR⟩)
      · exfalso
        apply he2
        have h := dvd_sub_int heR heL
        have heq : (y + g) - (y - g) = 2 * g := by omega
        rwa [heq] at h
    · -- Right edge: inward neighbour `y - g` is in the window.
      exact Or.inr (Or.inr (Or.inr
        ⟨by omega, hedgeR (by omega), hmarkL hL⟩))
  · -- Left edge: inward neighbour `y + g` is in the window
    -- (otherwise both neighbours are outside, giving `3N ≤ 2g`).
    have hR : y + g < x + 3 * N := by omega
    exact Or.inr (Or.inr (Or.inl
      ⟨by omega, hedgeL (by omega), hmarkR hR⟩))

/-- Claim 3, uniqueness of interior slots A/B: two interior one-type
steps through `y` with the same slot pattern satisfy
`d ∣ g - g'` and `e ∣ g - g'` with `|g - g'| < N/2` (both in
`[N/2, N)`); a nonzero difference would equal `±d` and `±e`,
contradicting `d ≠ e` with `d, e > 0`.  Hence `g = g'`: at most one
step per interior slot. -/
theorem slot_interior_unique {N d e g g' : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (hglo : N ≤ 2 * g) (hghi : g < N)
    (hg'lo : N ≤ 2 * g') (hg'hi : g' < N)
    (h1 : d ∣ (g - g')) (h2 : e ∣ (g - g')) : g = g' := by
  by_cases hc : g = g'
  · exact hc
  · exfalso
    have hd : 0 < d := by omega
    have he : 0 < e := by omega
    rcases multiple_eq_or_neg hd h1 (by omega) (by omega) (by omega)
      with h | h <;>
      rcases multiple_eq_or_neg he h2 (by omega) (by omega) (by omega)
        with h' | h' <;> omega

/-- Claim 3, uniqueness of edge slots C/D (either edge): two edge
steps through `y` with the same inward row `r ∈ {d, e}` satisfy
`r ∣ g - g'` with `|g - g'| < N/4` (both in `[3N/4, N)`) and
`r ≥ N/3`, forcing `g = g'`: at most one step per edge slot. -/
theorem slot_edge_unique {N r g g' : Int} (_hN : 0 < N)
    (hrlo : N ≤ 3 * r)
    (hglo : 3 * N ≤ 4 * g) (hghi : g < N)
    (hg'lo : 3 * N ≤ 4 * g') (hg'hi : g' < N)
    (h : r ∣ (g - g')) : g = g' := by
  have hr : 0 < r := by omega
  have h0 := eq_zero_of_dvd_between hr h (by omega) (by omega)
  omega

/-! ### Left-edge triples, assembled from slot divisibilities

Slot data (left edge; second hits as in the written proof):
A: `d ∣ y-gA`, `e ∣ y+gA`, `d ∣ y+2gA`;  B: `e ∣ y-gB`, `d ∣ y+gB`,
`e ∣ y+2gB`;  C: `d ∣ y+gC`, `e ∣ y+2gC`;  D: `e ∣ y+gD`,
`d ∣ y+2gD`.  Edge steps have `y - g ≤ x`, interior steps
`x < y - g`, so an edge and an interior step through `y` differ. -/

/-- Left-edge same-e pair D+A impossible, from slot divisibilities
(covers triples A+B+D and C+D+A). -/
theorem left_da_impossible {N x y d e gD gA : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (hDlo : 3 * N ≤ 4 * gD) (hDhi : gD < N)
    (hAlo : N ≤ 2 * gA) (hAhi : gA < N)
    (hedge : y - gD ≤ x) (hint : x < y - gA)
    (hD : e ∣ (y + gD)) (hD2 : d ∣ (y + 2 * gD))
    (hA : e ∣ (y + gA)) (hA2 : d ∣ (y + 2 * gA)) : False := by
  apply same_e_pair_impossible hN hdlo hdhi helo hde hDlo hDhi hAlo
    hAhi (by omega)
  · have h := dvd_sub_int hD hA
    have heq : (y + gD) - (y + gA) = gD - gA := by omega
    rwa [heq] at h
  · have h := dvd_sub_int hD2 hA2
    have heq : (y + 2 * gD) - (y + 2 * gA) = 2 * (gD - gA) := by omega
    rwa [heq] at h

/-- Left-edge triple A+B+C impossible, from slot divisibilities:
C+B forces `e = 2d` (Lemma 2), then A+B forces `d ∣ 2gA`. -/
theorem left_abc_impossible {N x y d e gA gB gC : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (_hAlo : N ≤ 2 * gA) (_hAhi : gA < N)
    (hBlo : N ≤ 2 * gB) (hBhi : gB < N)
    (hClo : 3 * N ≤ 4 * gC) (hChi : gC < N)
    (hedge : y - gC ≤ x) (hint : x < y - gB)
    (hA1 : d ∣ (y - gA)) (hA2 : e ∣ (y + gA))
    (hB1 : e ∣ (y - gB)) (hB2 : d ∣ (y + gB)) (hB3 : e ∣ (y + 2 * gB))
    (hC1 : d ∣ (y + gC)) (hC2 : e ∣ (y + 2 * gC))
    (hthread : ¬ d ∣ 2 * gA) : False := by
  have hforces : gC = gB + d ∧ e = 2 * d := by
    apply same_d_pair_forces hN hdlo hdhi helo hde hClo hChi hBlo
      hBhi (by omega)
    · have h := dvd_sub_int hC1 hB2
      have heq : (y + gC) - (y + gB) = gC - gB := by omega
      rwa [heq] at h
    · have h := dvd_sub_int hC2 hB3
      have heq : (y + 2 * gC) - (y + 2 * gB) = 2 * (gC - gB) := by omega
      rwa [heq] at h
  obtain ⟨-, he2d⟩ := hforces
  apply abc_impossible (gB := gB) _ _ hthread
  · -- `d ∣ gA - gB`: `d ∣ y - gA` and `d ∣ y - gB` (via `e = 2d`).
    have hdB : d ∣ (y - gB) := by
      apply dvd_of_two_mul_dvd (d := d)
      rwa [← he2d]
    have h := dvd_sub_int hdB hA1
    have heq : (y - gB) - (y - gA) = gA - gB := by omega
    rwa [heq] at h
  · -- `d ∣ gA + gB`: `e ∣ y + gA` and `e ∣ y - gB` give `e ∣ gA + gB`.
    have he : e ∣ (gA + gB) := by
      have h := dvd_sub_int hA2 hB1
      have heq : (y + gA) - (y - gB) = gA + gB := by omega
      rwa [heq] at h
    apply dvd_of_two_mul_dvd (d := d)
    rwa [← he2d]

/-- Left-edge triple C+D+B impossible, from slot divisibilities:
C+B forces `e = 2d`, `gC = gB + d` (Lemma 2), then Lemma 4. -/
theorem left_cdb_impossible {N x y d e gB gC gD : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hehi : 4 * e < 3 * N) (hde : d ≠ e)
    (hBlo : N ≤ 2 * gB) (hBhi : gB < N)
    (hClo : 3 * N ≤ 4 * gC) (hChi : gC < N)
    (hDlo : 3 * N ≤ 4 * gD) (hDhi : gD < N)
    (hedge : y - gC ≤ x) (hint : x < y - gB)
    (hB1 : e ∣ (y - gB)) (hB2 : d ∣ (y + gB)) (hB3 : e ∣ (y + 2 * gB))
    (hC1 : d ∣ (y + gC)) (hC2 : e ∣ (y + 2 * gC))
    (hD1 : e ∣ (y + gD)) : False := by
  have hforces : gC = gB + d ∧ e = 2 * d := by
    apply same_d_pair_forces hN hdlo hdhi helo hde hClo hChi hBlo
      hBhi (by omega)
    · have h := dvd_sub_int hC1 hB2
      have heq : (y + gC) - (y + gB) = gC - gB := by omega
      rwa [heq] at h
    · have h := dvd_sub_int hC2 hB3
      have heq : (y + 2 * gC) - (y + 2 * gB) = 2 * (gC - gB) := by omega
      rwa [heq] at h
  obtain ⟨hgC, he2d⟩ := hforces
  apply cdb_impossible hN hdlo hehi he2d hgC hBlo hBhi hClo hChi
    hDlo hDhi
  · have h := dvd_sub_int hD1 hB1
    have heq : (y + gD) - (y - gB) = gD + gB := by omega
    rwa [heq] at h
  · have h := dvd_sub_int hC2 hD1
    have heq : (y + 2 * gC) - (y + gD) = 2 * gC - gD := by omega
    rwa [heq] at h

/-! ### Right-edge mirror

Slot data (right edge; inward neighbour is `y - g`, second hit
`y - 2g`): A: `d ∣ y-gA`, `e ∣ y+gA`, `e ∣ y-2gA`;  B: `e ∣ y-gB`,
`d ∣ y+gB`, `d ∣ y-2gB`;  C: `d ∣ y-gC`, `e ∣ y-2gC`;  D:
`e ∣ y-gD`, `d ∣ y-2gD`.  Same-inward pairs are now C+A (d-side)
and D+B (e-side); every triple contains one of them.  Edge steps
have `x + 3N ≤ y + g`, interior steps `y + g < x + 3N`. -/

/-- Right-edge same-e pair D+B impossible, from slot divisibilities
(covers triples A+B+D and B+C+D).  Mirror of `left_da_impossible`. -/
theorem right_db_impossible {N x y d e gD gB : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (hDlo : 3 * N ≤ 4 * gD) (hDhi : gD < N)
    (hBlo : N ≤ 2 * gB) (hBhi : gB < N)
    (hedge : x + 3 * N ≤ y + gD) (hint : y + gB < x + 3 * N)
    (hD : e ∣ (y - gD)) (hD2 : d ∣ (y - 2 * gD))
    (hB : e ∣ (y - gB)) (hB2 : d ∣ (y - 2 * gB)) : False := by
  apply same_e_pair_impossible hN hdlo hdhi helo hde hDlo hDhi hBlo
    hBhi (by omega)
  · have h := dvd_sub_int hB hD
    have heq : (y - gB) - (y - gD) = gD - gB := by omega
    rwa [heq] at h
  · have h := dvd_sub_int hB2 hD2
    have heq : (y - 2 * gB) - (y - 2 * gD) = 2 * (gD - gB) := by omega
    rwa [heq] at h

/-- Right-edge triple A+B+C impossible, from slot divisibilities:
C+A forces `e = 2d` (Lemma 2 mirrored), then A+B forces `d ∣ 2gA`. -/
theorem right_abc_impossible {N x y d e gA gB gC : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hde : d ≠ e)
    (hAlo : N ≤ 2 * gA) (hAhi : gA < N)
    (_hBlo : N ≤ 2 * gB) (_hBhi : gB < N)
    (hClo : 3 * N ≤ 4 * gC) (hChi : gC < N)
    (hedge : x + 3 * N ≤ y + gC) (hint : y + gA < x + 3 * N)
    (hA1 : d ∣ (y - gA)) (hA2 : e ∣ (y + gA)) (hA3 : e ∣ (y - 2 * gA))
    (hB1 : e ∣ (y - gB)) (_hB2 : d ∣ (y + gB))
    (hC1 : d ∣ (y - gC)) (hC2 : e ∣ (y - 2 * gC))
    (hthread : ¬ d ∣ 2 * gA) : False := by
  have hforces : gC = gA + d ∧ e = 2 * d := by
    apply same_d_pair_forces hN hdlo hdhi helo hde hClo hChi hAlo
      hAhi (by omega)
    · have h := dvd_sub_int hA1 hC1
      have heq : (y - gA) - (y - gC) = gC - gA := by omega
      rwa [heq] at h
    · have h := dvd_sub_int hA3 hC2
      have heq : (y - 2 * gA) - (y - 2 * gC) = 2 * (gC - gA) := by omega
      rwa [heq] at h
  obtain ⟨-, he2d⟩ := hforces
  apply abc_impossible (gB := gB) _ _ hthread
  · have hdB : d ∣ (y - gB) := by
      apply dvd_of_two_mul_dvd (d := d)
      rwa [← he2d]
    have h := dvd_sub_int hdB hA1
    have heq : (y - gB) - (y - gA) = gA - gB := by omega
    rwa [heq] at h
  · have he : e ∣ (gA + gB) := by
      have h := dvd_sub_int hA2 hB1
      have heq : (y + gA) - (y - gB) = gA + gB := by omega
      rwa [heq] at h
    apply dvd_of_two_mul_dvd (d := d)
    rwa [← he2d]

/-- Right-edge triple A+C+D impossible, from slot divisibilities:
C+A forces `e = 2d`, `gC = gA + d` (Lemma 2 mirrored), then the
Lemma 4 range argument with `gA` in the role of `gB`. -/
theorem right_acd_impossible {N x y d e gA gC gD : Int} (hN : 0 < N)
    (hdlo : N ≤ 3 * d) (hdhi : 2 * d < N)
    (helo : 3 * N ≤ 7 * e) (hehi : 4 * e < 3 * N) (hde : d ≠ e)
    (hAlo : N ≤ 2 * gA) (hAhi : gA < N)
    (hClo : 3 * N ≤ 4 * gC) (hChi : gC < N)
    (hDlo : 3 * N ≤ 4 * gD) (hDhi : gD < N)
    (hedge : x + 3 * N ≤ y + gC) (hint : y + gA < x + 3 * N)
    (hA1 : d ∣ (y - gA)) (hA2 : e ∣ (y + gA)) (hA3 : e ∣ (y - 2 * gA))
    (hC1 : d ∣ (y - gC)) (hC2 : e ∣ (y - 2 * gC))
    (hD1 : e ∣ (y - gD)) : False := by
  have hforces : gC = gA + d ∧ e = 2 * d := by
    apply same_d_pair_forces hN hdlo hdhi helo hde hClo hChi hAlo
      hAhi (by omega)
    · have h := dvd_sub_int hA1 hC1
      have heq : (y - gA) - (y - gC) = gC - gA := by omega
      rwa [heq] at h
    · have h := dvd_sub_int hA3 hC2
      have heq : (y - 2 * gA) - (y - 2 * gC) = 2 * (gC - gA) := by omega
      rwa [heq] at h
  obtain ⟨hgC, he2d⟩ := hforces
  apply cdb_impossible hN hdlo hehi he2d hgC hAlo hAhi hClo hChi
    hDlo hDhi
  · have h := dvd_sub_int hA2 hD1
    have heq : (y + gA) - (y - gD) = gD + gA := by omega
    rwa [heq] at h
  · have h := dvd_sub_int hD1 hC2
    have heq : (y - gD) - (y - 2 * gC) = 2 * gC - gD := by omega
    rwa [heq] at h

/-! ### Counting composition: `|T| ≤ 6` and the shape closure

Per-mark one-type ≤ 2 is the content of the triple theorems above
plus slot classification/uniqueness (three distinct one-type steps
through one mark occupy three distinct slots, on a fixed edge side;
every such triple is excluded on both edges).  Both-type ≤ 2 is
`both_type_no_three`.  The counting composition and the final
arithmetic against #174's pair-ledger bounds are recorded here;
instantiating the counts and ledger bounds from #174's definitions
remains the residual step, so this is not yet an f₃ closure. -/

/-- Threaded total: both-type ≤ 2 plus one-type ≤ 2 through each of
the two outside marks gives `|T| ≤ 6`. -/
theorem threaded_total_le_six {b o1 o2 t : Int}
    (hb : b ≤ 2) (h1 : o1 ≤ 2) (h2 : o2 ≤ 2) (ht : t = b + o1 + o2) :
    t ≤ 6 := by omega

/-- Shape closure arithmetic, (8,5)/(8,6): #174's pair ledger gives
`|S| ≤ 9 + |T|`; with `|T| ≤ 6` this gives `|S| ≤ 15 < 16`. -/
theorem shape_eight_close {s t : Int} (ht : t ≤ 6)
    (hledger : s ≤ 9 + t) : s < 16 := by omega

/-- Shape closure arithmetic, (7,6): #174's pair ledger gives
`|S| ≤ 8 + |T|`; with `|T| ≤ 6` this gives `|S| ≤ 14 < 16`. -/
theorem shape_seven_close {s t : Int} (ht : t ≤ 6)
    (hledger : s ≤ 8 + t) : s < 16 := by omega

end Erdos650PerMark

#print axioms Erdos650PerMark.row_ranges
#print axioms Erdos650PerMark.multiple_eq_of_between
#print axioms Erdos650PerMark.same_e_pair_impossible
#print axioms Erdos650PerMark.same_d_pair_forces
#print axioms Erdos650PerMark.abc_impossible
#print axioms Erdos650PerMark.cdb_impossible
#print axioms Erdos650PerMark.abd_acd_impossible
#print axioms Erdos650PerMark.dvd_sub_int
#print axioms Erdos650PerMark.dvd_neg_int
#print axioms Erdos650PerMark.dvd_of_two_mul_dvd
#print axioms Erdos650PerMark.multiple_eq_or_neg
#print axioms Erdos650PerMark.eq_zero_of_dvd_between
#print axioms Erdos650PerMark.both_type_k_le_three
#print axioms Erdos650PerMark.both_type_no_three
#print axioms Erdos650PerMark.one_type_large
#print axioms Erdos650PerMark.edge_large_left
#print axioms Erdos650PerMark.edge_large_right
#print axioms Erdos650PerMark.slot_classification
#print axioms Erdos650PerMark.slot_interior_unique
#print axioms Erdos650PerMark.slot_edge_unique
#print axioms Erdos650PerMark.left_da_impossible
#print axioms Erdos650PerMark.left_abc_impossible
#print axioms Erdos650PerMark.left_cdb_impossible
#print axioms Erdos650PerMark.right_db_impossible
#print axioms Erdos650PerMark.right_abc_impossible
#print axioms Erdos650PerMark.right_acd_impossible
#print axioms Erdos650PerMark.threaded_total_le_six
#print axioms Erdos650PerMark.shape_eight_close
#print axioms Erdos650PerMark.shape_seven_close
