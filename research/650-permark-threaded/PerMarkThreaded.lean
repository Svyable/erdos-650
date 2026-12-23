/-
Erdős 650, open-3N variant — per-mark one-type threaded steps ≤ 2:
the arithmetic core (Lemmas 1–4 of the written proof of 2026-12-23).

Exact label: this file formalizes, in core Lean (no Mathlib), the
divisibility/range argument that excludes three occupied slots
{A, B, C, D} through one outside mark `y`, in the left-edge case
(the right-edge case is the mirror image, swapping the roles of the
two neighbours; it is not formalized here).

Hypotheses are the facts the written proof derives before Lemmas 1–4:
row ranges from hit counts (proved below as `row_ranges`), edge steps
in [3N/4, N), interior one-type steps in [N/2, N), and the slot
divisibilities including second hits.  The reduction claims 1–3
(both-type ≤ 2, one-type ≥ N/2, slot classification/uniqueness) and
PR #174's pair ledger are NOT re-proved here; this is the arithmetic
core only, and no f₃ closure is claimed from this file alone.
Open-3N variant only; the original 2N problem is untouched.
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

end Erdos650PerMark

#print axioms Erdos650PerMark.row_ranges
#print axioms Erdos650PerMark.multiple_eq_of_between
#print axioms Erdos650PerMark.same_e_pair_impossible
#print axioms Erdos650PerMark.same_d_pair_forces
#print axioms Erdos650PerMark.abc_impossible
#print axioms Erdos650PerMark.cdb_impossible
#print axioms Erdos650PerMark.abd_acd_impossible
