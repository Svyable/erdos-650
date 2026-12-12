/-
  Erdős Problem 650 — Solution.

  Proves, with definition and statements identical to `Challenge.lean`
  / formal-conjectures `FormalConjectures/ErdosProblems/650.lean`
  (main 9c07ad10, fetched 2026-12-11):

  * `erdos_650.parts.i` — `f m = min m ⌈2√m⌉₊` (van Doorn–Li–Tang
    [VLT26], arXiv:2603.28636; Lean formalization by van Doorn with
    Aristotle, ported in `Solution/Port.lean` with attribution);
  * `erdos_650.parts.ii` — `¬ ∀ m, f m ≤ √m` (corollary at `m = 2`);
  * `erdos_650.variants.erdos_selfridge` — `f (m^2) ≤ 2m`
    (Erdős–Selfridge [Er78]/[Er86c]; corollary of the exact formula).

  `erdos_650.variants.erdos_suranyi` is already registered
  (PALOMAR-2026-12-04-000087) and is not claimed here.

  The one new step in this package is the bridge `f_eq_erdos_f`: the
  formal-conjectures definition (sets `A ⊆ {1,…,N}`, intervals of
  length `2N` in `[1,∞)`) and the ported definition `erdos_f`
  (positive sets `A`, intervals of length `2·max A` at any real
  offset, integer `b`) have the same admissible `r`. Forward: take
  `N = max A`. Backward: the matching property at offset `x` is
  periodic with period `∏ a ∈ A` (every `a ∈ A` divides the period),
  so shift the offset up to `≥ 1`, apply the fc property at
  `N = max A`, and shift the matching back down.

  Classical formalization/port plus corollaries — not new mathematics,
  no novel resolution claimed.
-/
import Solution.Port

namespace Erdos650

/--
`f m` is the largest `r` such that whenever `A ⊆ {1, …, N}` has `m` elements, every interval
in `[1, ∞)` of length `2 * N` contains `r` distinct integers `b 0, …, b (r - 1)`, each `b i`
being divisible by some `a i ∈ A`, where `a 0, …, a (r - 1)` are distinct. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

/-- The fc admissible set and the ported `erdos_f` admissible set agree. -/
theorem admissible_eq (m : ℕ) :
    {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}
    = {r : ℕ | ∀ (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.card = m →
        ∀ (x : ℝ), HasDivMatching A (Finset.Ioo ⌊x⌋ ⌈x + 2 * ↑(A.sup id)⌉) r} := by
  ext r
  constructor
  · -- fc property ⇒ ported property, by periodicity with period `∏ a ∈ A`.
    intro hr A hApos hAcard x
    set L := ∏ a ∈ A, a with hL
    have hLpos : 0 < L := Finset.prod_pos hApos
    obtain ⟨k, hk⟩ := exists_nat_gt (1 - x)
    have hshift : (1 : ℝ) ≤ x + (k * L : ℕ) := by
      have h1 : (k : ℝ) ≤ ((k * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right k hLpos
      push_cast at h1
      push_cast
      linarith
    have hAsub : A ⊆ Finset.Icc 1 (A.sup id) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨hApos a ha, Finset.le_sup (f := id) ha⟩
    obtain ⟨a, b, ha_inj, hb_inj, haA, hbI, hab⟩ :=
      hr (A.sup id) A hAsub hAcard (x + (k * L : ℕ)) hshift
    refine ⟨a, fun i => (b i : ℤ) - (k * L : ℕ), ha_inj, ?_, haA, ?_, ?_⟩
    · intro i j hij
      apply hb_inj
      have : (b i : ℤ) = (b j : ℤ) := by linarith [hij]
      exact_mod_cast this
    · intro i
      obtain ⟨hlo, hhi⟩ := hbI i
      rw [Finset.mem_Ioo]
      constructor
      · have h1 : x < ((b i : ℤ) - (k * L : ℕ) : ℝ) := by
          push_cast
          push_cast at hlo
          linarith
        have h2 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
        have h3 : (⌊x⌋ : ℝ) < (((b i : ℤ) - (k * L : ℕ) : ℤ) : ℝ) := by
          push_cast
          push_cast at h1
          linarith
        exact_mod_cast h3
      · have h1 : ((b i : ℤ) - (k * L : ℕ) : ℝ) < x + 2 * ((A.sup id : ℕ) : ℝ) := by
          push_cast
          push_cast at hhi
          linarith
        have h2 : x + 2 * ((A.sup id : ℕ) : ℝ) ≤ ⌈x + 2 * ((A.sup id : ℕ) : ℝ)⌉ :=
          Int.le_ceil _
        have h3 : (((b i : ℤ) - (k * L : ℕ) : ℤ) : ℝ)
            < (⌈x + 2 * ((A.sup id : ℕ) : ℝ)⌉ : ℝ) := by
          push_cast
          push_cast at h1
          linarith
        exact_mod_cast h3
    · intro i
      have haL : a i ∣ L := Finset.dvd_prod_of_mem _ (haA i)
      have h1 : (a i : ℤ) ∣ (b i : ℤ) := by exact_mod_cast hab i
      have h2 : (a i : ℤ) ∣ ((k * L : ℕ) : ℤ) := by
        exact_mod_cast Dvd.dvd.mul_left haL k
      exact dvd_sub h1 h2
  · -- Ported property ⇒ fc property: `max A ≤ N`, and `b > x ≥ 1` is a natural.
    intro hr N A hAsub hAcard x hx
    have hApos : ∀ a ∈ A, 0 < a := fun a ha => (Finset.mem_Icc.mp (hAsub ha)).1
    have hsup : A.sup id ≤ N :=
      Finset.sup_le fun a ha => (Finset.mem_Icc.mp (hAsub ha)).2
    obtain ⟨a, b, ha_inj, hb_inj, haA, hbI, hab⟩ := hr A hApos hAcard x
    have hbpos : ∀ i, 0 < b i := by
      intro i
      have hmem := Finset.mem_Ioo.mp (hbI i)
      have h1 : x < (b i : ℝ) := by
        have hfloor : (⌊x⌋ : ℝ) < (b i : ℝ) := by exact_mod_cast hmem.1
        have : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
        have h2 : (⌊x⌋ : ℝ) + 1 ≤ (b i : ℝ) := by
          have : ⌊x⌋ + 1 ≤ b i := hmem.1
          exact_mod_cast this
        linarith
      have : (0 : ℝ) < (b i : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨a, fun i => (b i).toNat, ha_inj, ?_, haA, ?_, ?_⟩
    · intro i j hij
      apply hb_inj
      have h1 : ((b i).toNat : ℤ) = ((b j).toNat : ℤ) := by exact_mod_cast hij
      rwa [Int.toNat_of_nonneg (hbpos i).le, Int.toNat_of_nonneg (hbpos j).le] at h1
    · intro i
      have hmem := Finset.mem_Ioo.mp (hbI i)
      have hcast : (((b i).toNat : ℕ) : ℝ) = (b i : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (hbpos i).le]
      rw [hcast, Set.mem_Ioo]
      constructor
      · have h2 : (⌊x⌋ : ℝ) + 1 ≤ (b i : ℝ) := by
          have : ⌊x⌋ + 1 ≤ b i := hmem.1
          exact_mod_cast this
        have h3 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
        linarith
      · have h2 : (b i : ℝ) < x + 2 * ((A.sup id : ℕ) : ℝ) := by
          have hle : b i + 1 ≤ ⌈x + 2 * ((A.sup id : ℕ) : ℝ)⌉ := hmem.2
          have hceil : (⌈x + 2 * ((A.sup id : ℕ) : ℝ)⌉ : ℝ) < x + 2 * ((A.sup id : ℕ) : ℝ) + 1 :=
            Int.ceil_lt_add_one _
          have hcast2 : ((b i + 1 : ℤ) : ℝ) ≤ (⌈x + 2 * ((A.sup id : ℕ) : ℝ)⌉ : ℝ) := by
            exact_mod_cast hle
          push_cast at hcast2
          linarith
        have hsupR : ((A.sup id : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsup
        linarith
    · intro i
      have h1 : (a i : ℤ) ∣ ((b i).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (hbpos i).le]
        exact hab i
      exact Int.natCast_dvd_natCast.mp h1

/-- The fc function `f` is the ported `erdos_f`. -/
theorem f_eq_erdos_f (m : ℕ) : f m = erdos_f m := by
  unfold f erdos_f
  rw [admissible_eq m]

theorem erdos_650.parts.i (m : ℕ) : f m = min m ⌈2 * Real.sqrt m⌉₊ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Nat.ceil_zero, min_eq_left (Nat.zero_le 0)]
    apply le_antisymm _ (Nat.zero_le _)
    apply csSup_le
    · exact ⟨0, fun N A _ _ x _ =>
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    · intro r hr
      by_contra h
      push_neg at h
      obtain ⟨a, b, -, -, haA, -, -⟩ := hr 0 ∅ (by simp) rfl 1 le_rfl
      exact absurd (haA ⟨0, h⟩) (Finset.notMem_empty _)
  · rw [f_eq_erdos_f]
    exact erdos_f_eq m hm

theorem erdos_650.parts.ii : ¬ ∀ m : ℕ, (f m : ℝ) ≤ Real.sqrt m := by
  intro h
  have h2 := h 2
  rw [erdos_650.parts.i 2] at h2
  have hceil : ⌈2 * Real.sqrt (2 : ℕ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by positivity)]
    constructor
    · have : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      push_cast
      linarith
    · have : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]
        constructor <;> norm_num
      push_cast
      linarith
  rw [hceil] at h2
  norm_num at h2
  have : Real.sqrt (2 : ℝ) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  push_cast at h2
  linarith

theorem erdos_650.variants.erdos_selfridge (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  rw [erdos_650.parts.i (m ^ 2)]
  apply le_trans (min_le_right _ _)
  have hsqrt : Real.sqrt ((m ^ 2 : ℕ) : ℝ) = m := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg m)
  rw [hsqrt]
  have : (2 : ℝ) * m = ((2 * m : ℕ) : ℝ) := by push_cast; ring
  rw [this, Nat.ceil_natCast]


/-- Named max-element equivalence: the fc admissible set (`A ⊆ [1,N]`,
intervals of length `2N`) equals the ported admissible set (positive `A`,
intervals of length `2 * max A`). This is exactly `admissible_eq`, named
for the bridge; no new mathematical claim. -/
theorem max_element_equiv (m : ℕ) :
    {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}
    = {r : ℕ | ∀ (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.card = m →
        ∀ (x : ℝ), HasDivMatching A (Finset.Ioo ⌊x⌋ ⌈x + 2 * ↑(A.sup id)⌉) r} :=
  admissible_eq m

end Erdos650

#print axioms Erdos650.erdos_650.parts.i
#print axioms Erdos650.erdos_650.parts.ii
#print axioms Erdos650.erdos_650.variants.erdos_selfridge
#print axioms Erdos650.max_element_equiv
