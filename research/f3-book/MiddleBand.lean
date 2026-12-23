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
* `collision_charge`, `window_center_collision`: equal-sum pairs of triples cross to
  equal-difference pairs that use an unselected cell, so `2 t q ≤ l (l r - q) + m t (t + 1)`.
* `window_single_small`: a family of at most 13 steps, each with exactly one middle hit and
  none aligned, is not deficient.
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

/-! ## The collision charge -/

private theorem tri_bound (b t : ℕ) : 2 * t * b ≤ b * b - b + t * (t + 1) := by
  have h1 : b ≤ b * b := Nat.le_mul_self b
  suffices h : 2 * t * b + b ≤ b * b + t * (t + 1) by omega
  rcases le_or_gt b t with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (k * k), Nat.zero_le k]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith [Nat.zero_le (k * k), Nat.zero_le k]

private theorem sum_scale (s : Finset ℕ) (f g : ℕ → ℕ) (c k : ℕ)
    (h : ∀ i ∈ s, c * f i ≤ g i + k) : c * ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i + s.card * k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha, Nat.mul_add, Nat.add_mul,
      Nat.one_mul]
    have := ih (fun i hi => h i (mem_insert_of_mem hi))
    have := h a (mem_insert_self _ _)
    omega

private theorem off_diag (A : Finset (ℕ × ℕ)) :
    A.card * A.card ≤ ((A ×ˢ A).filter fun p => p.1 ≠ p.2).card + A.card := by
  have u := card_union_add_card_inter ((A ×ˢ A).filter fun p => p.1 ≠ p.2)
    ((A ×ˢ A).filter fun p => p.1 = p.2)
  have cover : A ×ˢ A ⊆ ((A ×ˢ A).filter fun p => p.1 ≠ p.2) ∪
      ((A ×ˢ A).filter fun p => p.1 = p.2) := by
    intro p hp
    by_cases h : p.1 = p.2
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
  have dsub : ((A ×ˢ A).filter fun p => p.1 = p.2) ⊆ A.image fun a => (a, a) := by
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p.1, (mem_product.mp hp).1, Prod.ext rfl h⟩
  have c1 := card_le_card cover
  rw [card_product] at c1
  have c2 := (card_le_card dsub).trans card_image_le
  omega

/-- **Collision charge.** Selected cells `E ⊆ L × R` (with `L` entirely below `R`) have
pairwise distinct differences and sums in `T`. Equal-sum pairs cross to equal-difference
pairs, and every such crossed pair contains an unselected cell, so for every `t`,
`2 t |E| ≤ |L| (|L| |R| - |E|) + |T| t (t + 1)`. -/
theorem collision_charge {L R T : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hE : E ⊆ L ×ˢ R) (sep : ∀ a ∈ L, ∀ c ∈ R, a < c)
    (inj : ∀ e ∈ E, ∀ e' ∈ E, e.2 - e.1 = e'.2 - e'.1 → e = e')
    (sums : ∀ e ∈ E, e.1 + e.2 ∈ T) (t : ℕ) :
    2 * t * E.card ≤ L.card * (L.card * R.card - E.card) + T.card * (t * (t + 1)) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      Q = (E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ p.1.1 + p.1.2 = p.2.1 + p.2.2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset (ℕ × ℕ), H = (L ×ˢ R) \ E := ⟨_, rfl⟩
  have hcard : H.card + E.card = L.card * R.card := by
    rw [hH, card_sdiff_add_card_eq_card hE, card_product]
  -- facts about a pair in `Q`
  have facts : ∀ x y u v : ℕ, ((x, y), (u, v)) ∈ Q →
      (x, y) ∈ E ∧ (u, v) ∈ E ∧ x ∈ L ∧ y ∈ R ∧ u ∈ L ∧ v ∈ R ∧ x + y = u + v ∧ x ≠ u ∧
        x < v ∧ u < y ∧ ¬ ((x, v) ∈ E ∧ (u, y) ∈ E) := by
    intro x y u v hp
    rw [hQ, mem_filter, mem_product] at hp
    obtain ⟨⟨eE0, fE0⟩, ne0, sm0⟩ := hp
    have eE : (x, y) ∈ E := eE0
    have fE : (u, v) ∈ E := fE0
    have ne : (x, y) ≠ (u, v) := ne0
    have sm : x + y = u + v := sm0
    have h1 := mem_product.mp (hE eE)
    have h2 := mem_product.mp (hE fE)
    have xv := sep x h1.1 v h2.2
    have uy := sep u h2.1 y h1.2
    have xu : x ≠ u := by
      intro hxu
      apply ne
      rw [hxu, show y = v by omega]
    refine ⟨eE, fE, h1.1, h1.2, h2.1, h2.2, sm, xu, xv, uy, ?_⟩
    rintro ⟨c1, c2⟩
    have := inj _ c1 _ c2 (by dsimp only; omega)
    exact xu (congrArg Prod.fst this)
  -- Step A: inject `Q` into (hole, left mark)
  have stepA : Q.card ≤ H.card * L.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      if (p.1.1, p.2.2) ∉ E then ((p.1.1, p.2.2), p.2.1) else ((p.2.1, p.1.2), p.2.1))
    · intro p hp
      obtain ⟨⟨x, y⟩, ⟨u, v⟩⟩ := p
      obtain ⟨-, -, xL, yR, uL, vR, -, -, -, -, both⟩ := facts x y u v (mem_coe.mp hp)
      show (if (x, v) ∉ E then ((x, v), u) else ((u, y), u)) ∈ H ×ˢ L
      by_cases hc : (x, v) ∈ E
      · rw [if_neg (not_not.mpr hc), mem_product, hH]
        exact ⟨mem_sdiff.mpr ⟨mem_product.mpr ⟨uL, yR⟩, fun hu => both ⟨hc, hu⟩⟩, uL⟩
      · rw [if_pos hc, mem_product, hH]
        exact ⟨mem_sdiff.mpr ⟨mem_product.mpr ⟨xL, vR⟩, hc⟩, uL⟩
    · intro p hp p' hp' e
      obtain ⟨⟨x, y⟩, ⟨u, v⟩⟩ := p
      obtain ⟨⟨x', y'⟩, ⟨u', v'⟩⟩ := p'
      obtain ⟨-, -, -, -, -, -, sm, xu, xv, uy, -⟩ := facts x y u v (mem_coe.mp hp)
      obtain ⟨-, -, -, -, -, -, sm', xu', xv', uy', -⟩ := facts x' y' u' v' (mem_coe.mp hp')
      change (if (x, v) ∉ E then ((x, v), u) else ((u, y), u)) =
        (if (x', v') ∉ E then ((x', v'), u') else ((u', y'), u')) at e
      by_cases hc : (x, v) ∈ E <;> by_cases hc' : (x', v') ∈ E
      · rw [if_neg (not_not.mpr hc), if_neg (not_not.mpr hc')] at e
        simp only [Prod.mk.injEq] at e
        obtain ⟨⟨e1, e2⟩, -⟩ := e
        have := inj _ hc _ hc' (by dsimp only; omega)
        simp only [Prod.mk.injEq] at this
        obtain ⟨t1, t2⟩ := this
        rw [e1, e2, t1, t2]
      · rw [if_neg (not_not.mpr hc), if_pos hc'] at e
        simp only [Prod.mk.injEq] at e
        omega
      · rw [if_pos hc, if_neg (not_not.mpr hc')] at e
        simp only [Prod.mk.injEq] at e
        omega
      · rw [if_pos hc, if_pos hc'] at e
        simp only [Prod.mk.injEq] at e
        obtain ⟨⟨e1, e2⟩, e3⟩ := e
        rw [e1, e2, e3, show y = y' by omega]
  -- Step B: count `Q` by the common sum
  have fib1 : E.card = ∑ s ∈ T, (E.filter fun e => e.1 + e.2 = s).card :=
    card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => e.1 + e.2) sums
  have mapQ : ∀ p ∈ Q, p.1.1 + p.1.2 ∈ T := by
    intro p hp
    rw [hQ, mem_filter, mem_product] at hp
    exact sums _ hp.1.1
  have fibQ : Q.card = ∑ s ∈ T, (Q.filter fun p => p.1.1 + p.1.2 = s).card :=
    card_eq_sum_card_fiberwise (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 + p.1.2) mapQ
  have eqs : ∀ s, (Q.filter fun p => p.1.1 + p.1.2 = s) =
      ((E.filter fun e => e.1 + e.2 = s) ×ˢ (E.filter fun e => e.1 + e.2 = s)).filter
        fun p => p.1 ≠ p.2 := by
    intro s
    ext ⟨a, c⟩
    simp only [hQ, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨aE, cE⟩, ne, sm⟩, hs⟩
      exact ⟨⟨⟨aE, hs⟩, ⟨cE, by rw [← sm]; exact hs⟩⟩, ne⟩
    · rintro ⟨⟨⟨aE, ha⟩, ⟨cE, hc⟩⟩, ne⟩
      exact ⟨⟨⟨aE, cE⟩, ne, by rw [ha, hc]⟩, ha⟩
  have perfib : ∀ s ∈ T, 2 * t * (E.filter fun e => e.1 + e.2 = s).card ≤
      (Q.filter fun p => p.1.1 + p.1.2 = s).card + t * (t + 1) := by
    intro s _
    rw [eqs s]
    have h1 := off_diag (E.filter fun e => e.1 + e.2 = s)
    have h2 := tri_bound (E.filter fun e => e.1 + e.2 = s).card t
    omega
  have hsum : 2 * t * ∑ s ∈ T, (E.filter fun e => e.1 + e.2 = s).card ≤
      ∑ s ∈ T, (Q.filter fun p => p.1.1 + p.1.2 = s).card + T.card * (t * (t + 1)) :=
    sum_scale T _ _ _ _ perfib
  rw [← fib1, ← fibQ] at hsum
  have hH' : H.card = L.card * R.card - E.card := by omega
  have stepA' : Q.card ≤ L.card * (L.card * R.card - E.card) := by
    rw [← hH', Nat.mul_comm]
    exact stepA
  omega

/-- The collision charge for center-single steps: with `l`, `m`, `r` the band counts and
`q` such steps, `2 t q ≤ l (l r - q) + m t (t + 1)` for every `t`. -/
theorem window_center_collision (W : Window x N S M) {T : Finset ℕ} (b : ℕ → ℕ)
    (sub : T ⊆ S) (single : ∀ d ∈ T, CenterSingle x N d (b d)) (t : ℕ) :
    2 * t * T.card ≤ (leftBand x N M).card *
        ((leftBand x N M).card * (rightBand x N M).card - T.card) +
      (midBand x N M).card * (t * (t + 1)) := by
  have tri := fun d (hd : d ∈ T) => window_center_triple W (sub hd) (single d hd)
  have injf : Set.InjOn (fun d => (b d - d, b d + d)) T := by
    intro d1 hd1 d2 hd2 e
    have h1 := (tri d1 (mem_coe.mp hd1)).1
    have h2 := (tri d2 (mem_coe.mp hd2)).1
    simp only [Prod.mk.injEq] at e
    omega
  have cE := card_image_of_injOn injf
  have col := collision_charge (L := leftBand x N M) (R := rightBand x N M)
    (T := (midBand x N M).image fun z => 2 * z) (E := T.image fun d => (b d - d, b d + d))
    (by
      intro e he
      obtain ⟨d, hd, rfl⟩ := mem_image.mp he
      exact mem_product.mpr ⟨(tri d hd).2.1, (tri d hd).2.2.2⟩)
    (by
      intro a ha c hc
      have h1 := (mem_filter.mp ha).2
      have h2 := (mem_filter.mp hc).2
      have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : (a : ℝ) < c := by linarith
      exact Nat.cast_lt.mp this)
    (by
      intro e he e' he' h
      obtain ⟨d1, hd1, rfl⟩ := mem_image.mp he
      obtain ⟨d2, hd2, rfl⟩ := mem_image.mp he'
      have h1 := (tri d1 hd1).1
      have h2 := (tri d2 hd2).1
      dsimp only at h
      rw [show d1 = d2 by omega])
    (by
      intro e he
      obtain ⟨d, hd, rfl⟩ := mem_image.mp he
      have h1 := (tri d hd).1
      exact mem_image.mpr ⟨b d, (tri d hd).2.2.1, by dsimp only; omega⟩)
    t
  rw [cE] at col
  have mle : ((midBand x N M).image fun z => 2 * z).card * (t * (t + 1)) ≤
      (midBand x N M).card * (t * (t + 1)) := Nat.mul_le_mul_right _ card_image_le
  omega

/-- The finite profile filter of the pure-three write-up, Section 2, as a Boolean check. -/
private def profileCheck : Bool :=
  (List.range 14).all fun q => (List.range q).all fun l => (List.range (q - l)).all fun m =>
    (List.range (q - l - m)).all fun r =>
      if q ≤ l * m ∧ q ≤ m * r ∧ q ≤ l * r then
        (List.range 14).any fun t => decide (l * (l * r - q) + m * (t * (t + 1)) < 2 * t * q)
      else true

private theorem profileCheck_true : profileCheck = true := by decide +kernel

/-- No band counts with `l + m + r < q ≤ 13` meet all three pair capacities and the collision
charge for every `t`. -/
private theorem profile_small {q l m r : ℕ} (hq : q < 14) (hl : l < q) (hm : m < q - l)
    (hr : r < q - l - m) (c1 : q ≤ l * m) (c2 : q ≤ m * r) (c3 : q ≤ l * r) :
    ∃ t < 14, l * (l * r - q) + m * (t * (t + 1)) < 2 * t * q := by
  have h0 := profileCheck_true
  unfold profileCheck at h0
  have h1 := List.all_eq_true.mp h0 q (List.mem_range.mpr hq)
  have h2 := List.all_eq_true.mp h1 l (List.mem_range.mpr hl)
  have h3 := List.all_eq_true.mp h2 m (List.mem_range.mpr hm)
  have h4 := List.all_eq_true.mp h3 r (List.mem_range.mpr hr)
  dsimp only at h4
  rw [if_pos ⟨c1, c2, c3⟩] at h4
  obtain ⟨t, ht, hd⟩ := List.any_eq_true.mp h4
  exact ⟨t, List.mem_range.mp ht, of_decide_eq_true hd⟩

/-- **At most thirteen center-single steps are never deficient.** If every step of a family of
at most 13 steps has exactly one hit in the middle band, and none is the aligned step `N`
with its middle hit at `x + 2N`, then the family has at least as many marks as steps. -/
theorem window_single_small (W : Window x N S M) (b : ℕ → ℕ) (deficit : M.card < S.card)
    (small : S.card ≤ 13) (single : ∀ d ∈ S, CenterSingle x N d (b d)) : False := by
  have cap := window_center_capacity W b (fun _ h => h) single
  have bs := window_band_sum N x M
  obtain ⟨t, -, hlt⟩ := profile_small (q := S.card) (l := (leftBand x N M).card)
    (m := (midBand x N M).card) (r := (rightBand x N M).card) (by omega) (by omega) (by omega)
    (by omega) cap.1 cap.2.1 cap.2.2
  have col := window_center_collision W b (fun _ h => h) single t
  omega

end F3Book

#print axioms F3Book.window_middle_hit
#print axioms F3Book.window_center_triple
#print axioms F3Book.center_capacity
#print axioms F3Book.window_center_capacity
#print axioms F3Book.window_band_sum
#print axioms F3Book.collision_charge
#print axioms F3Book.window_center_collision
#print axioms F3Book.window_single_small
