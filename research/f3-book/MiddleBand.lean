import F3Book.WindowAnchor

/-!
# The middle band: center-single triples and their pair capacities

Companion to `MIDDLE-BAND.md`. Split the exact real open window `(x, x + 3N)` into the
bands `(x, x + N]`, `(x + N, x + 2N]` and `(x + 2N, x + 3N)`.

* `window_middle_hit`: every selected step has a hit in the middle band.
* `window_center_triple`: a step with exactly one middle hit `b`, other than the aligned
  step `N` with `b = x + 2N`, has its three consecutive hits `b - d`, `b`, `b + d` one in
  each band.
* `center_capacity`: any two coordinates of such triples determine the step, so the
  number of these steps is at most `l * m`, `m * r` and `l * r`.
* `window_center_capacity`: the same in the window, with `l`, `m`, `r` the band counts.
* `window_band_sum`: the three band counts add up to at most the number of marks.
-/

namespace F3Book
open Finset

variable {x : ℝ} {N : ℕ} {S M : Finset ℕ}

/-- Marks in the left band `(x, x + N]`. -/
noncomputable def leftBand (x : ℝ) (N : ℕ) (M : Finset ℕ) : Finset ℕ :=
  M.filter fun m => (m : ℝ) ≤ x + N

/-- Marks in the middle band `(x + N, x + 2N]`. -/
noncomputable def midBand (x : ℝ) (N : ℕ) (M : Finset ℕ) : Finset ℕ :=
  M.filter fun m => x + N < (m : ℝ) ∧ (m : ℝ) ≤ x + 2*N

/-- Marks in the right band `(x + 2N, x + 3N)`. -/
noncomputable def rightBand (x : ℝ) (N : ℕ) (M : Finset ℕ) : Finset ℕ :=
  M.filter fun m => x + 2*N < (m : ℝ)

/-- `b` is the only multiple of `d` in the middle band, and `(d, b)` is not the aligned
pair `d = N`, `b = x + 2N`. -/
def CenterSingle (x : ℝ) (N d b : ℕ) : Prop :=
  d ∣ b ∧ x + N < (b : ℝ) ∧ (b : ℝ) ≤ x + 2*N ∧
    (∀ c : ℕ, d ∣ c → x + N < (c : ℝ) → (c : ℝ) ≤ x + 2*N → c = b) ∧
    ¬ (d = N ∧ (b : ℝ) = x + 2*N)

theorem window_middle_hit (W : Window x N S M) (ne : M.Nonempty) {d : ℕ} (hd : d ∈ S) :
    ∃ b : ℕ, d ∣ b ∧ x + N < (b : ℝ) ∧ (b : ℝ) ≤ x + 2*N ∧ b ∈ M := by
  obtain ⟨dp, dN⟩ := W.steps d hd
  have dNr : (d : ℝ) ≤ N := Nat.cast_le.mpr dN
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast dp
  have hx := W.left
  obtain ⟨m, hm⟩ := ne
  have mx := ((W.marks m).mp hm).1
  have ex : ∃ n : ℕ, x + N < ((d * n : ℕ) : ℝ) := by
    refine ⟨m + N, ?_⟩
    have h1 : ((m + N : ℕ) : ℝ) ≤ ((d * (m + N) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ dp)
    push_cast at h1 ⊢
    linarith
  have hs := Nat.find_spec ex
  have pos : Nat.find ex ≠ 0 := by
    intro e
    rw [e, Nat.mul_zero, Nat.cast_zero] at hs
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have lower := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  rw [not_lt] at lower
  have split : d * Nat.find ex = d * (Nat.find ex - 1) + d := by
    rw [Nat.mul_sub_one]
    have : d ≤ d * Nat.find ex := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero pos)
    omega
  have up : ((d * Nat.find ex : ℕ) : ℝ) ≤ x + 2*N := by
    rw [split, Nat.cast_add]
    linarith
  refine ⟨d * Nat.find ex, dvd_mul_right _ _, hs, up, ?_⟩
  rw [W.marks]
  refine ⟨by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)], by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)], d, hd, dvd_mul_right _ _⟩

theorem window_center_triple (W : Window x N S M) {d b : ℕ} (hd : d ∈ S)
    (h : CenterSingle x N d b) :
    d ≤ b ∧ b - d ∈ leftBand x N M ∧ b ∈ midBand x N M ∧ b + d ∈ rightBand x N M := by
  obtain ⟨dv, lo, hi, only, na⟩ := h
  obtain ⟨dp, dN⟩ := W.steps d hd
  have dNr : (d : ℝ) ≤ N := Nat.cast_le.mpr dN
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast dp
  have hx := W.left
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have db : d ≤ b := by
    have : (d : ℝ) < b := by linarith
    exact (Nat.cast_lt.mp this).le
  have cs : ((b - d : ℕ) : ℝ) = b - d := Nat.cast_sub db
  have ca : ((b + d : ℕ) : ℝ) = b + d := Nat.cast_add b d
  obtain ⟨k, hk⟩ := dv
  have dvs : d ∣ b - d := ⟨k - 1, by rw [hk, Nat.mul_sub_one]⟩
  have dva : d ∣ b + d := ⟨k + 1, by rw [hk, Nat.mul_add_one]⟩
  -- the left neighbour stays in the left band
  have lft : ((b - d : ℕ) : ℝ) ≤ x + N := by
    by_contra hc
    rw [not_le] at hc
    have e := only (b - d) dvs hc (by rw [cs]; linarith)
    omega
  -- the right neighbour leaves the middle band
  have rgt : x + 2*N < ((b + d : ℕ) : ℝ) := by
    by_contra hc
    rw [not_lt] at hc
    have e := only (b + d) dva (by rw [ca]; linarith) hc
    omega
  have rlt : ((b + d : ℕ) : ℝ) < x + 3*N := by
    rw [ca]
    rcases lt_or_eq_of_le (show (b : ℝ) + d ≤ x + 3*N by linarith) with h | h
    · exact h
    · exfalso
      apply na
      have bN : (b : ℝ) = x + 2*N := by linarith
      have dN' : (d : ℝ) = N := by linarith
      exact ⟨by exact_mod_cast dN', bN⟩
  refine ⟨db, ?_, ?_, ?_⟩
  · refine mem_filter.mpr ⟨(W.marks _).mpr ⟨by rw [cs]; linarith, by rw [cs]; linarith,
      d, hd, dvs⟩, lft⟩
  · refine mem_filter.mpr ⟨(W.marks _).mpr ⟨by linarith, by linarith,
      d, hd, ⟨k, hk⟩⟩, lo, hi⟩
  · refine mem_filter.mpr ⟨(W.marks _).mpr ⟨by linarith, rlt, d, hd, dva⟩, rgt⟩

theorem center_capacity {T L C R : Finset ℕ} (b : ℕ → ℕ)
    (h : ∀ d ∈ T, d ≤ b d ∧ b d - d ∈ L ∧ b d ∈ C ∧ b d + d ∈ R) :
    T.card ≤ L.card * C.card ∧ T.card ≤ C.card * R.card ∧ T.card ≤ L.card * R.card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_product]
    apply card_le_card_of_injOn (fun d => (b d - d, b d))
    · intro d hd
      have hh := h d (mem_coe.mp hd)
      simp only [mem_coe, mem_product]
      exact ⟨hh.2.1, hh.2.2.1⟩
    · intro d1 hd1 d2 hd2 e
      have h1 := (h d1 (mem_coe.mp hd1)).1
      have h2 := (h d2 (mem_coe.mp hd2)).1
      simp only [Prod.mk.injEq] at e
      omega
  · rw [← card_product]
    apply card_le_card_of_injOn (fun d => (b d, b d + d))
    · intro d hd
      have hh := h d (mem_coe.mp hd)
      simp only [mem_coe, mem_product]
      exact ⟨hh.2.2.1, hh.2.2.2⟩
    · intro d1 hd1 d2 hd2 e
      simp only [Prod.mk.injEq] at e
      omega
  · rw [← card_product]
    apply card_le_card_of_injOn (fun d => (b d - d, b d + d))
    · intro d hd
      have hh := h d (mem_coe.mp hd)
      simp only [mem_coe, mem_product]
      exact ⟨hh.2.1, hh.2.2.2⟩
    · intro d1 hd1 d2 hd2 e
      have h1 := (h d1 (mem_coe.mp hd1)).1
      have h2 := (h d2 (mem_coe.mp hd2)).1
      simp only [Prod.mk.injEq] at e
      omega

theorem window_center_capacity (W : Window x N S M) {T : Finset ℕ} (b : ℕ → ℕ)
    (sub : T ⊆ S) (single : ∀ d ∈ T, CenterSingle x N d (b d)) :
    T.card ≤ (leftBand x N M).card * (midBand x N M).card ∧
    T.card ≤ (midBand x N M).card * (rightBand x N M).card ∧
    T.card ≤ (leftBand x N M).card * (rightBand x N M).card :=
  center_capacity b fun d hd => window_center_triple W (sub hd) (single d hd)

theorem window_band_sum (N : ℕ) (x : ℝ) (M : Finset ℕ) :
    (leftBand x N M).card + (midBand x N M).card + (rightBand x N M).card ≤ M.card := by
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : leftBand x N M ∩ midBand x N M = ∅ := by
    ext m
    simp only [leftBand, midBand, mem_inter, mem_filter, Finset.notMem_empty, iff_false]
    intro h
    linarith [h.1.2, h.2.2.1]
  have i2 : (leftBand x N M ∪ midBand x N M) ∩ rightBand x N M = ∅ := by
    ext m
    simp only [leftBand, midBand, rightBand, mem_inter, mem_union, mem_filter,
      Finset.notMem_empty, iff_false]
    intro h
    rcases h.1 with h1 | h1
    · linarith [h1.2, h.2.2]
    · linarith [h1.2.2, h.2.2]
  have u1 := card_union_add_card_inter (leftBand x N M) (midBand x N M)
  have u2 := card_union_add_card_inter (leftBand x N M ∪ midBand x N M) (rightBand x N M)
  rw [i1, card_empty] at u1
  rw [i2, card_empty] at u2
  have sub : (leftBand x N M ∪ midBand x N M) ∪ rightBand x N M ⊆ M := by
    intro m hm
    simp only [leftBand, midBand, rightBand, mem_union, mem_filter] at hm
    rcases hm with (h | h) | h <;> exact h.1
  have := card_le_card sub
  omega

end F3Book

#print axioms F3Book.window_middle_hit
#print axioms F3Book.window_center_triple
#print axioms F3Book.center_capacity
#print axioms F3Book.window_center_capacity
#print axioms F3Book.window_band_sum
