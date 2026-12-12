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

end Erdos650

#print axioms Erdos650.erdos_650.parts.i
#print axioms Erdos650.erdos_650.parts.ii
#print axioms Erdos650.erdos_650.variants.erdos_selfridge


namespace Erdos650

def Good3 (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good3 m r}

theorem good3_le {m r : ℕ} (h : Good3 m r) : r ≤ m := by
  classical
  obtain ⟨a,b,ha,hb,haA,hbI,hd⟩ :=
    h m (Finset.Icc 1 m) (by simp) (by simp) 1 (by norm_num)
  have hi : (Finset.univ.image a : Finset ℕ) ⊆ Finset.Icc 1 m :=
    Finset.image_subset_iff.mpr (fun i _ => haA i)
  have hc := Finset.card_le_card hi
  simpa [Finset.card_image_of_injective _ ha] using hc

theorem f3_le (m : ℕ) : f3 m ≤ m := by
  unfold f3
  apply csSup_le'
  intro r hr
  exact good3_le hr

theorem f3_eq_of_good3 {m : ℕ} (h : Good3 m m) : f3 m = m := by
  apply le_antisymm (f3_le m)
  unfold f3
  exact le_csSup (show BddAbove {r : ℕ | Good3 m r} from
    ⟨m, fun r hr => good3_le hr⟩) h

noncomputable def interval3 (N : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range ⌈x + 3 * (N : ℝ)⌉₊).filter
    (fun b => x < (b : ℝ) ∧ (b : ℝ) < x + 3 * (N : ℝ))

noncomputable def nbr3 (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ :=
  (interval3 N x).filter (fun b => a ∣ b)

noncomputable def gamma3 (N : ℕ) (x : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (nbr3 N x)

theorem mem_interval3 {N b : ℕ} {x : ℝ} (h : b ∈ interval3 N x) :
    (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) := by
  classical
  unfold interval3 at h
  exact (Finset.mem_filter.mp h).2

theorem good3_of_hall {m : ℕ}
    (hall : ∀ N : ℕ, ∀ S ⊆ Finset.Icc 1 N, S.card ≤ m → ∀ x : ℝ,
      1 ≤ x → S.card ≤ (gamma3 N x S).card) : Good3 m m := by
  classical
  intro N A hA hc x hx
  let t : A → Finset ℕ := fun a => nbr3 N x a.1
  have hHall : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
    intro S
    let U := S.image (fun a : A => a.1)
    have hU : U.card = S.card :=
      Finset.card_image_of_injOn (fun a _ b _ h => Subtype.ext h)
    have hsub : U ⊆ Finset.Icc 1 N := by
      intro u hu
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      exact hA a.2
    have hle : U.card ≤ m := by
      rw [hU, ← hc]
      simpa using Finset.card_le_univ S
    have he : gamma3 N x U = S.biUnion t := by
      ext b
      simp [gamma3, U, t, Finset.mem_biUnion]
    rw [← hU, ← he]
    exact hall N U hsub hle x hx
  obtain ⟨g,hg,hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let e : Fin m ≃ A := Fintype.equivOfCardEq (by simpa using hc.symm)
  refine ⟨fun i => (e i).1, fun i => g (e i), ?_, hg.comp e.injective,
    fun i => (e i).2, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro i
    exact mem_interval3 (Finset.mem_filter.mp (hmem (e i))).1
  · intro i
    exact (Finset.mem_filter.mp (hmem (e i))).2

theorem nine_hall_arithmetic {s g : ℕ} (hs : s ≤ 9)
    (hpair : 6*s ≤ g*(g-1)+4) (hno : ¬ (s = 9 ∧ g = 8)) : s ≤ g := by
  by_contra h
  have hg : g ≤ 8 := by omega
  interval_cases g <;> norm_num at hpair hno <;> omega

theorem f3_nine_of_pair_and_exclusion
    (pair_bound : ∀ N : ℕ, ∀ S ⊆ Finset.Icc 1 N, S.card ≤ 9 →
      ∀ x : ℝ, 1 ≤ x →
      6*S.card ≤ (gamma3 N x S).card*((gamma3 N x S).card-1)+4)
    (exclude_eight : ∀ N : ℕ, ∀ S ⊆ Finset.Icc 1 N, S.card = 9 →
      ∀ x : ℝ, 1 ≤ x → (gamma3 N x S).card ≠ 8) :
    f3 9 = 9 := by
  apply f3_eq_of_good3
  apply good3_of_hall
  intro N S hS hs x hx
  apply nine_hall_arithmetic hs (pair_bound N S hS hs x hx)
  rintro ⟨h9,h8⟩
  exact exclude_eight N S hS h9 x hx h8

theorem good_triple_thirds {N a b x : ℝ}
    (ha : a < N) (hfirst : x < b) (hfirst' : b ≤ x+a)
    (hthird : b+2*a < x+3*N) (hfourth : x+3*N ≤ b+3*a) :
    x < b ∧ b < x+N ∧
    x+N < b+a ∧ b+a < x+2*N ∧
    x+2*N < b+2*a ∧ b+2*a < x+3*N := by
  constructor
  · exact hfirst
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · exact hthird

theorem thirds_card_pattern {l m r : ℕ} (h : l+m+r = 8)
    (hlm : 6 ≤ l*m) (hmr : 6 ≤ m*r) (hlr : 6 ≤ l*r) :
    (l=2 ∧ m=3 ∧ r=3) ∨ (l=3 ∧ m=2 ∧ r=3) ∨
    (l=3 ∧ m=3 ∧ r=2) := by
  have hl : l ≤ 8 := by omega
  have hm : m ≤ 8 := by omega
  interval_cases l <;> interval_cases m <;>
    norm_num at hlm hmr hlr h ⊢ <;> omega

/- The two interval lemmas are addressed by the candidate closure below; exact-head Lean CI is required. -/

end Erdos650

#print axioms Erdos650.good3_le
#print axioms Erdos650.f3_le
#print axioms Erdos650.f3_eq_of_good3
#print axioms Erdos650.mem_interval3
#print axioms Erdos650.good3_of_hall
#print axioms Erdos650.nine_hall_arithmetic
#print axioms Erdos650.f3_nine_of_pair_and_exclusion
#print axioms Erdos650.good_triple_thirds
#print axioms Erdos650.thirds_card_pattern


namespace Erdos650

private theorem four_in_finset {W : Finset ℤ} {a b c d : ℤ}
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : 4 ≤ W.card := by
  have hsub : ({a,b,c,d} : Finset ℤ) ⊆ W := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a,b,c,d} : Finset ℤ).card = 4 := by
    have hac : a < c := hab.trans hbc
    have had : a < d := hac.trans hcd
    have hbd : b < d := hbc.trans hcd
    simp [ne_of_lt hab, ne_of_lt hac, ne_of_lt had,
      ne_of_lt hbc, ne_of_lt hbd, ne_of_lt hcd]
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem affine_grid_23 {X Y Z : Finset ℤ} (hX : X.card = 2) (hY : Y.card = 3)
    (h : ∀ x ∈ X, ∀ y ∈ Y, 2*y-x ∈ Z) : 4 ≤ Z.card := by
  let e := X.orderEmbOfFin hX
  let f := Y.orderEmbOfFin hY
  have he (i : Fin 2) : e i ∈ X := X.orderEmbOfFin_mem hX i
  have hf (i : Fin 3) : f i ∈ Y := Y.orderEmbOfFin_mem hY i
  have hx : e 0 < e 1 := e.strictMono (by decide)
  have hy1 : f 0 < f 1 := f.strictMono (by decide)
  have hy2 : f 1 < f 2 := f.strictMono (by decide)
  exact four_in_finset (h _ (he 1) _ (hf 0)) (h _ (he 0) _ (hf 0))
    (h _ (he 0) _ (hf 1)) (h _ (he 0) _ (hf 2))
    (by omega) (by omega) (by omega)

theorem affine_grid_32 {X Y Z : Finset ℤ} (hX : X.card = 3) (hY : Y.card = 2)
    (h : ∀ x ∈ X, ∀ y ∈ Y, 2*y-x ∈ Z) : 4 ≤ Z.card := by
  let e := X.orderEmbOfFin hX
  let f := Y.orderEmbOfFin hY
  have he (i : Fin 3) : e i ∈ X := X.orderEmbOfFin_mem hX i
  have hf (i : Fin 2) : f i ∈ Y := Y.orderEmbOfFin_mem hY i
  have hx1 : e 0 < e 1 := e.strictMono (by decide)
  have hx2 : e 1 < e 2 := e.strictMono (by decide)
  have hy : f 0 < f 1 := f.strictMono (by decide)
  exact four_in_finset (h _ (he 2) _ (hf 0)) (h _ (he 1) _ (hf 0))
    (h _ (he 0) _ (hf 0)) (h _ (he 0) _ (hf 1))
    (by omega) (by omega) (by omega)

private theorem pair_projection_bound {S : Finset ℕ} {U V : Finset ℤ}
    {u v : ℕ → ℤ}
    (hm : ∀ a ∈ S, u a ∈ U ∧ v a ∈ V)
    (hi : Set.InjOn (fun a => (u a,v a)) (↑S : Set ℕ)) :
    S.card ≤ U.card * V.card := by
  have hsub : S.image (fun a => (u a,v a)) ⊆ U.product V := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr (hm a ha)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hi, Finset.card_product] at hc

private theorem pair_projection_full {S : Finset ℕ} {U V : Finset ℤ}
    {u v : ℕ → ℤ}
    (hm : ∀ a ∈ S, u a ∈ U ∧ v a ∈ V)
    (hi : Set.InjOn (fun a => (u a,v a)) (↑S : Set ℕ))
    (hc : U.card * V.card ≤ S.card) :
    ∀ x ∈ U, ∀ y ∈ V, ∃ a ∈ S, u a = x ∧ v a = y := by
  have hsub : S.image (fun a => (u a,v a)) ⊆ U.product V := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr (hm a ha)
  have he : S.image (fun a => (u a,v a)) = U.product V := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_product,Finset.card_image_of_injOn hi]
    exact hc
  intro x hx y hy
  have hmem : (x,y) ∈ S.image (fun a => (u a,v a)) := by
    rw [he]
    exact Finset.mem_product.mpr ⟨hx,hy⟩
  obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp hmem
  exact ⟨a,ha,congrArg Prod.fst heq,congrArg Prod.snd heq⟩

private theorem thirds_card_pattern_le {l m r : ℕ} (h : l+m+r ≤ 8)
    (hlm : 6 ≤ l*m) (hmr : 6 ≤ m*r) (hlr : 6 ≤ l*r) :
    (l=2 ∧ m=3 ∧ r=3) ∨ (l=3 ∧ m=2 ∧ r=3) ∨
    (l=3 ∧ m=3 ∧ r=2) := by
  have hl : l ≤ 8 := by omega
  have hm : m ≤ 8 := by omega
  interval_cases l <;> interval_cases m <;>
    norm_num at hlm hmr hlr h ⊢ <;> omega

/-- Six distinct-step arithmetic progressions cannot have one point in each
of three disjoint blocks whose combined cardinality is at most eight. -/
theorem six_good_triples_impossible
    (S : Finset ℕ) (L M R : Finset ℤ) (x y z : ℕ → ℤ)
    (hS : 6 ≤ S.card) (hcard : L.card + M.card + R.card ≤ 8)
    (hm : ∀ a ∈ S, x a ∈ L ∧ y a ∈ M ∧ z a ∈ R)
    (hg : ∀ a ∈ S, y a - x a = (a : ℤ) ∧ z a - y a = (a : ℤ)) :
    False := by
  have hLM : ∀ a ∈ S, x a ∈ L ∧ y a ∈ M := fun a ha =>
    ⟨(hm a ha).1,(hm a ha).2.1⟩
  have hMR : ∀ a ∈ S, y a ∈ M ∧ z a ∈ R := fun a ha =>
    (hm a ha).2
  have hLR : ∀ a ∈ S, x a ∈ L ∧ z a ∈ R := fun a ha =>
    ⟨(hm a ha).1,(hm a ha).2.2⟩
  have hiLM : Set.InjOn (fun a => (x a,y a)) (↑S : Set ℕ) := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have e1 := (hg a ha).1
    have e2 := (hg b hb).1
    exact_mod_cast (show (a : ℤ) = (b : ℤ) by
      change x a = x b at h1
      change y a = y b at h2
      omega)
  have hiMR : Set.InjOn (fun a => (y a,z a)) (↑S : Set ℕ) := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have e1 := (hg a ha).2
    have e2 := (hg b hb).2
    exact_mod_cast (show (a : ℤ) = (b : ℤ) by
      change y a = y b at h1
      change z a = z b at h2
      omega)
  have hiLR : Set.InjOn (fun a => (x a,z a)) (↑S : Set ℕ) := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have hga := hg a ha
    have hgb := hg b hb
    exact_mod_cast (show (a : ℤ) = (b : ℤ) by
      change x a = x b at h1
      change z a = z b at h2
      omega)
  have hlm := pair_projection_bound hLM hiLM
  have hmr := pair_projection_bound hMR hiMR
  have hlr := pair_projection_bound hLR hiLR
  rcases thirds_card_pattern_le hcard (hS.trans hlm) (hS.trans hmr)
    (hS.trans hlr) with ⟨hl,hm',hr⟩ | ⟨hl,hm',hr⟩ | ⟨hl,hm',hr⟩
  · have hfull := pair_projection_full hLM hiLM
      (show L.card * M.card ≤ S.card by rw [hl,hm']; omega)
    have hc : 4 ≤ R.card := affine_grid_23 hl hm' (by
      intro u hu v hv
      obtain ⟨a,ha,hx,hy⟩ := hfull u hu v hv
      have eq : 2*v-u = z a := by have := hg a ha; omega
      rw [eq]
      exact (hm a ha).2.2)
    omega
  · have hfull := pair_projection_full hLM hiLM
      (show L.card * M.card ≤ S.card by rw [hl,hm']; omega)
    have hc : 4 ≤ R.card := affine_grid_32 hl hm' (by
      intro u hu v hv
      obtain ⟨a,ha,hx,hy⟩ := hfull u hu v hv
      have eq : 2*v-u = z a := by have := hg a ha; omega
      rw [eq]
      exact (hm a ha).2.2)
    omega
  · have hfull := pair_projection_full hMR hiMR
      (show M.card * R.card ≤ S.card by rw [hm',hr]; omega)
    have hc : 4 ≤ L.card := affine_grid_23 hr hm' (by
      intro u hu v hv
      obtain ⟨a,ha,hy,hz⟩ := hfull v hv u hu
      have eq : 2*v-u = x a := by have := hg a ha; omega
      rw [eq]
      exact (hm a ha).1)
    omega

end Erdos650

#print axioms Erdos650.affine_grid_23
#print axioms Erdos650.affine_grid_32
#print axioms Erdos650.six_good_triples_impossible


namespace Erdos650

noncomputable def first3 (x : ℝ) (a : ℕ) : ℕ :=
  (⌊x⌋₊ / a + 1)*a

theorem first3_spec {x : ℝ} {a : ℕ} (hx : 1 ≤ x) (ha : 0 < a) :
    a ∣ first3 x a ∧ x < (first3 x a : ℝ) ∧
    (first3 x a : ℝ) ≤ x+(a : ℝ) := by
  have hf := Nat.floor_le (show 0 ≤ x by linarith)
  have hf' := Nat.lt_floor_add_one x
  have hmod := Nat.mod_lt ⌊x⌋₊ ha
  have hdiv := Nat.mod_add_div ⌊x⌋₊ a
  have he : first3 x a = a*(⌊x⌋₊/a)+a := by
    unfold first3
    ring
  have h1 : ⌊x⌋₊+1 ≤ first3 x a := by rw [he]; omega
  have h2 : first3 x a ≤ ⌊x⌋₊+a := by rw [he]; omega
  have h1r : (⌊x⌋₊ : ℝ)+1 ≤ (first3 x a : ℝ) := by exact_mod_cast h1
  have h2r : (first3 x a : ℝ) ≤ (⌊x⌋₊ : ℝ)+(a : ℝ) := by exact_mod_cast h2
  refine ⟨?_,by linarith,by linarith⟩
  exact ⟨⌊x⌋₊/a+1,by unfold first3; ring⟩

theorem multiple_mem_gamma3 {N a k : ℕ} {S : Finset ℕ} {x : ℝ}
    (haS : a ∈ S) (ha : 0 < a) (hx : 1 ≤ x)
    (hu : ((first3 x a + k*a : ℕ) : ℝ) < x+3*(N : ℝ)) :
    first3 x a + k*a ∈ gamma3 N x S := by
  classical
  have hf := first3_spec hx ha
  have hl : x < ((first3 x a+k*a : ℕ) : ℝ) := by
    push_cast
    have hn : 0 ≤ (k : ℝ)*(a : ℝ) := by positivity
    linarith [hf.2.1]
  unfold gamma3
  apply Finset.mem_biUnion.mpr
  refine ⟨a,haS,?_⟩
  unfold nbr3
  apply Finset.mem_filter.mpr
  constructor
  · unfold interval3
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hu),hl,hu⟩
  · exact dvd_add hf.1 (dvd_mul_left _ _)

def GoodDiv3 (N : ℕ) (x : ℝ) (a : ℕ) : Prop :=
  N < 2*a ∧ a < N ∧ x+3*(N : ℝ) ≤ ((first3 x a+3*a : ℕ) : ℝ)

noncomputable def cost3 (N : ℕ) (x : ℝ) (a : ℕ) : ℕ := by
  classical
  exact if a=N then 1 else if 2*a<N then 5 else if 2*a=N then 4
    else if GoodDiv3 N x a then 3 else 5

def pairIndices3 (N a i : ℕ) : ℕ × ℕ :=
  if 2*a≤N then (i,i+1) else
    match i with
    | 0 => (0,1)
    | 1 => (1,2)
    | 2 => (0,2)
    | 3 => (2,3)
    | _ => (1,3)

noncomputable def edge3 (N : ℕ) (x : ℝ) (a i : ℕ) : ℕ × ℕ :=
  (first3 x a+(pairIndices3 N a i).1*a,
   first3 x a+(pairIndices3 N a i).2*a)

private theorem cost3_le_five (N : ℕ) (x : ℝ) (a : ℕ) : cost3 N x a ≤ 5 := by
  classical
  unfold cost3
  split_ifs <;> omega

private theorem pairIndices3_bounds {N a i : ℕ} {x : ℝ}
    (ha : 0 < a) (haN : a ≤ N) (hi : i < cost3 N x a) :
    let I := pairIndices3 N a i
    I.1 < I.2 ∧ I.2 ≤ 5 ∧ (a=N → I.2≤1) ∧
    (2*a=N → I.2≤4) ∧ (N<2*a → I.2≤3) ∧
    (GoodDiv3 N x a → I.2≤2) := by
  classical
  dsimp only
  unfold cost3 at hi
  split_ifs at hi <;> interval_cases i <;>
    unfold pairIndices3 <;> split_ifs <;>
    simp_all [GoodDiv3] <;> omega

private theorem point3_upper_of_index {N a i k : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (ha : 0 < a) (haN : a ≤ N)
    (hi : i < cost3 N x a) (hk : k ≤ (pairIndices3 N a i).2) :
    ((first3 x a+k*a : ℕ) : ℝ) < x+3*(N : ℝ) := by
  classical
  have hf := (first3_spec hx ha).2.2
  have hb := pairIndices3_bounds ha haN hi
  dsimp only at hb
  obtain ⟨hlt,h5,h1,h4,h3,h2⟩ := hb
  have hmul (B : ℕ) (hB : k ≤ B) :
      (k : ℝ)*(a : ℝ) ≤ (B : ℝ)*(a : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right a hB
  push_cast
  by_cases he : a=N
  · have hk' := hmul 1 (hk.trans (h1 he))
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [he] at hf hk' ⊢
    linarith
  · by_cases hs : 2*a<N
    · have hk' := hmul 5 (hk.trans h5)
      have hs' : (2 : ℝ)*(a : ℝ) < N := by exact_mod_cast hs
      linarith
    · by_cases hhalf : 2*a=N
      · have hk' := hmul 4 (hk.trans (h4 hhalf))
        have he' : (2 : ℝ)*(a : ℝ) = N := by exact_mod_cast hhalf
        have hpos : (0 : ℝ) < a := by exact_mod_cast ha
        linarith
      · have hwide : N<2*a := by omega
        have hltN : a<N := by omega
        by_cases hg : GoodDiv3 N x a
        · have hk' := hmul 2 (hk.trans (h2 hg))
          have hlt' : (a : ℝ) < N := by exact_mod_cast hltN
          linarith
        · have hk' := hmul 3 (hk.trans (h3 hwide))
          have hfourth : ((first3 x a+3*a : ℕ) : ℝ) < x+3*(N : ℝ) := by
            by_contra hno
            exact hg ⟨hwide,hltN,le_of_not_gt hno⟩
          push_cast at hfourth
          linarith

private theorem edge3_valid {N a i : ℕ} {S : Finset ℕ} {x : ℝ}
    (hx : 1 ≤ x) (haS : a ∈ S) (ha : 0 < a) (haN : a ≤ N)
    (hi : i < cost3 N x a) :
    (edge3 N x a i).1 ∈ gamma3 N x S ∧
    (edge3 N x a i).2 ∈ gamma3 N x S ∧
    (edge3 N x a i).1 < (edge3 N x a i).2 := by
  have hb := pairIndices3_bounds ha haN hi
  dsimp only at hb
  unfold edge3
  refine ⟨multiple_mem_gamma3 haS ha hx (point3_upper_of_index hx ha haN hi hb.1.le),
    multiple_mem_gamma3 haS ha hx (point3_upper_of_index hx ha haN hi le_rfl),?_⟩
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hb.1 ha) _

private theorem edge3_injective {N a c i j : ℕ} {x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (haN : a ≤ N) (hcN : c ≤ N)
    (hi : i < cost3 N x a) (hj : j < cost3 N x c)
    (he : edge3 N x a i = edge3 N x c j) : a=c ∧ i=j := by
  have hi5 := hi.trans_le (cost3_le_five N x a)
  have hj5 := hj.trans_le (cost3_le_five N x c)
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  have hac : a=c := by
    by_cases hA : 2*a≤N <;> by_cases hC : 2*c≤N <;>
      interval_cases i <;> interval_cases j <;>
      simp [edge3,pairIndices3,hA,hC] at h1 h2 <;> omega
  subst c
  refine ⟨rfl,?_⟩
  by_cases hA : 2*a≤N <;> interval_cases i <;> interval_cases j <;>
    simp [edge3,pairIndices3,hA] at h1 h2 ⊢ <;> omega

open scoped BigOperators

private theorem ordered_pair_capacity {P : Finset (ℕ × ℕ)} {V : Finset ℕ}
    (h : ∀ z ∈ P, z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 < z.2) :
    2*P.card ≤ V.card*(V.card-1) := by
  classical
  let Q := P.image Prod.swap
  let D := V.image (fun a => (a,a))
  have hinj : Function.Injective (Prod.swap : ℕ×ℕ → ℕ×ℕ) := by
    intro a b he
    simpa using congrArg Prod.swap he
  have hQcard : Q.card = P.card := Finset.card_image_of_injective _ hinj
  have hDisj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hz hq
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hq
    have hlt := (h z hz).2.2
    have hlt' := (h v hv).2.2
    rw [← he] at hlt
    change v.2 < v.1 at hlt
    omega
  have hDsub : D ⊆ V.product V := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨hv,hv⟩
  have hDcard : D.card = V.card := by
    apply Finset.card_image_of_injective
    intro a b he
    exact congrArg Prod.fst he
  have hmem {z : ℕ×ℕ} (h1 : z.1 ∈ V) (h2 : z.2 ∈ V) (hne : z.1 ≠ z.2) :
      z ∈ V.product V \ D := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_product.mpr ⟨h1,h2⟩,?_⟩
    intro hd
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hd
    exact hne ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
  have hsub : P ∪ Q ⊆ V.product V \ D := by
    intro z hz
    rcases Finset.mem_union.mp hz with hp | hq
    · have hv := h z hp
      exact hmem hv.1 hv.2.1 (ne_of_lt hv.2.2)
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      have hh := h v hv
      exact hmem hh.2.1 hh.1 (ne_of_gt hh.2.2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hDisj,hQcard,
    Finset.card_sdiff_of_subset hDsub,Finset.card_product,hDcard] at hc
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

theorem selected_pair_capacity3 (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (x : ℝ) (hx : 1 ≤ x) :
    2*(∑ a ∈ S, cost3 N x a) ≤
      (gamma3 N x S).card*((gamma3 N x S).card-1) := by
  classical
  let T := S.sigma (fun a => Finset.range (cost3 N x a))
  let E := T.image (fun p : Σ _ : ℕ, ℕ => edge3 N x p.1 p.2)
  have ht : T.card = ∑ a ∈ S, cost3 N x a := by
    simp [T, Finset.card_sigma]
  have hi : Set.InjOn (fun p : Σ _ : ℕ, ℕ => edge3 N x p.1 p.2)
      (↑T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨a,i⟩ hp ⟨b,j⟩ hq he
    have hpa := Finset.mem_sigma.mp hp
    have hpb := Finset.mem_sigma.mp hq
    have hA := Finset.mem_Icc.mp (hS hpa.1)
    have hB := Finset.mem_Icc.mp (hS hpb.1)
    obtain ⟨hab,hij⟩ := edge3_injective (by omega : 0<a) (by omega : 0<b)
      hA.2 hB.2 (Finset.mem_range.mp hpa.2) (Finset.mem_range.mp hpb.2) he
    subst b
    subst j
    rfl
  have hc : E.card = T.card := Finset.card_image_of_injOn hi
  have hE : ∀ z ∈ E, z.1 ∈ gamma3 N x S ∧ z.2 ∈ gamma3 N x S ∧ z.1 < z.2 := by
    intro z hz
    obtain ⟨⟨a,i⟩,ha,rfl⟩ := Finset.mem_image.mp hz
    have hh := Finset.mem_sigma.mp ha
    have hA := Finset.mem_Icc.mp (hS hh.1)
    exact edge3_valid hx hh.1 (by omega) hA.2 (Finset.mem_range.mp hh.2)
  have hb := ordered_pair_capacity hE
  rw [hc,ht] at hb
  exact hb

private theorem indicator_card (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ a ∈ S, (if p a then 1 else 0 : ℕ)) = (S.filter p).card := by
  rw [← Finset.sum_filter]
  simp

private theorem eq_filter_card_le_one (S : Finset ℕ) (N : ℕ) :
    (S.filter (fun a => a=N)).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

private theorem half_filter_card_le_one (S : Finset ℕ) (N : ℕ) :
    (S.filter (fun a => 2*a=N)).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  have h1 := (Finset.mem_filter.mp ha).2
  have h2 := (Finset.mem_filter.mp hb).2
  omega

theorem threeN_pair_bound (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (x : ℝ) (hx : 1 ≤ x) :
    6*S.card ≤ (gamma3 N x S).card*((gamma3 N x S).card-1)+4 := by
  classical
  have h1 : ∑ a ∈ S, (3 : ℕ) ≤
      ∑ a ∈ S, (cost3 N x a+2*(if a=N then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro a ha
    unfold cost3
    split_ifs <;> omega
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, indicator_card] at h1
  have h2 := eq_filter_card_le_one S N
  have h3 := selected_pair_capacity3 N S hS x hx
  omega

theorem six_good_of_eight (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (x : ℝ) (hx : 1 ≤ x)
    (hs : S.card = 9) (hg : (gamma3 N x S).card = 8) :
    6 ≤ (S.filter (GoodDiv3 N x)).card := by
  classical
  have h1 : ∑ a ∈ S, (5 : ℕ) ≤
      ∑ a ∈ S, (cost3 N x a+2*(if GoodDiv3 N x a then 1 else 0)+
        4*(if a=N then 1 else 0)+(if 2*a=N then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro a ha
    unfold cost3
    split_ifs <;> omega
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, indicator_card] at h1
  have h2 := eq_filter_card_le_one S N
  have h3 := half_filter_card_le_one S N
  have h4 := selected_pair_capacity3 N S hS x hx
  rw [hg] at h4
  norm_num at h4
  omega

end Erdos650

#print axioms Erdos650.first3_spec
#print axioms Erdos650.multiple_mem_gamma3
#print axioms Erdos650.selected_pair_capacity3
#print axioms Erdos650.threeN_pair_bound
#print axioms Erdos650.six_good_of_eight


namespace Erdos650

theorem threeN_exclude_eight (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hs : S.card = 9)
    (x : ℝ) (hx : 1 ≤ x) : (gamma3 N x S).card ≠ 8 := by
  classical
  intro hg
  let G := S.filter (GoodDiv3 N x)
  let u : ℕ → ℤ := fun a => (first3 x a : ℤ)
  let v : ℕ → ℤ := fun a => ((first3 x a+a : ℕ) : ℤ)
  let w : ℕ → ℤ := fun a => ((first3 x a+2*a : ℕ) : ℤ)
  let L := G.image u
  let M := G.image v
  let R := G.image w
  let Z := (gamma3 N x S).image (fun b : ℕ => (b : ℤ))
  have hG : 6 ≤ G.card := six_good_of_eight N S hS x hx hs hg
  have hdata (a : ℕ) (ha : a ∈ G) : a ∈ S ∧ 0 < a ∧
      a<N ∧ x+3*(N : ℝ) ≤ ((first3 x a+3*a : ℕ) : ℝ) := by
    have hh := Finset.mem_filter.mp ha
    have hA := Finset.mem_Icc.mp (hS hh.1)
    exact ⟨hh.1,by omega,hh.2.2.1,hh.2.2.2⟩
  have hpoint (a : ℕ) (ha : a ∈ G) (k : ℕ) (hk : k≤2) :
      first3 x a+k*a ∈ gamma3 N x S := by
    obtain ⟨haS,hpos,hlt,hfourth⟩ := hdata a ha
    have hf := (first3_spec hx hpos).2.2
    have hm : (k : ℝ)*(a : ℝ) ≤ 2*(a : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right a hk
    have hlt' : (a : ℝ) < N := by exact_mod_cast hlt
    apply multiple_mem_gamma3 haS hpos hx
    push_cast
    linarith
  have hthirds (a : ℕ) (ha : a ∈ G) :
      (u a : ℝ) < x+(N : ℝ) ∧
      x+(N : ℝ) < (v a : ℝ) ∧
      (v a : ℝ) < x+2*(N : ℝ) ∧
      x+2*(N : ℝ) < (w a : ℝ) := by
    obtain ⟨haS,hpos,hlt,hfourth⟩ := hdata a ha
    have hf := first3_spec hx hpos
    have hlt' : (a : ℝ) < N := by exact_mod_cast hlt
    push_cast at hfourth
    have hthird : (first3 x a : ℝ)+2*(a : ℝ) < x+3*(N : ℝ) := by
      linarith [hf.2.2]
    have hh := good_triple_thirds hlt' hf.2.1 hf.2.2 hthird hfourth
    dsimp [u,v,w]
    push_cast
    exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩
  have hL : L ⊆ Z := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨first3 x a,by simpa using hpoint a ha 0 (by omega),rfl⟩
  have hM : M ⊆ Z := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨first3 x a+a,by simpa using hpoint a ha 1 (by omega),rfl⟩
  have hR : R ⊆ Z := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨first3 x a+2*a,hpoint a ha 2 (by omega),rfl⟩
  have hLM : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro t htL htM
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp htL
    obtain ⟨b,hb,he'⟩ := Finset.mem_image.mp htM
    have eq : u a = v b := he.trans he'.symm
    have hl := (hthirds a ha).1
    rw [eq] at hl
    linarith [(hthirds b hb).2.1]
  have hLR : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro t htL htR
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp htL
    obtain ⟨b,hb,he'⟩ := Finset.mem_image.mp htR
    have eq : u a = w b := he.trans he'.symm
    have hl := (hthirds a ha).1
    rw [eq] at hl
    linarith [(hthirds b hb).2.2.2,Nat.cast_nonneg (α := ℝ) N]
  have hMR : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro t htM htR
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp htM
    obtain ⟨b,hb,he'⟩ := Finset.mem_image.mp htR
    have eq : v a = w b := he.trans he'.symm
    have hl := (hthirds a ha).2.2.1
    rw [eq] at hl
    linarith [(hthirds b hb).2.2.2]
  have hUnion : Disjoint (L ∪ M) R := by
    apply Finset.disjoint_left.mpr
    intro t ht htR
    rcases Finset.mem_union.mp ht with htL | htM
    · exact Finset.disjoint_left.mp hLR htL htR
    · exact Finset.disjoint_left.mp hMR htM htR
  have hZ : Z.card = 8 := by
    have hc : Z.card = (gamma3 N x S).card := by
      apply Finset.card_image_of_injective
      intro a b he
      exact_mod_cast he
    exact hc.trans hg
  have hcard : L.card+M.card+R.card ≤ 8 := by
    have hb := Finset.card_le_card (Finset.union_subset (Finset.union_subset hL hM) hR)
    rwa [Finset.card_union_of_disjoint hUnion,Finset.card_union_of_disjoint hLM,hZ] at hb
  apply six_good_triples_impossible G L M R u v w hG hcard
  · intro a ha
    exact ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ ha,
      Finset.mem_image_of_mem _ ha⟩
  · intro a ha
    dsimp [u,v,w]
    push_cast
    constructor <;> ring

theorem f3_nine : f3 9 = 9 := by
  apply f3_nine_of_pair_and_exclusion
  · intro N S hS _ x hx
    exact threeN_pair_bound N S hS x hx
  · intro N S hS hs x hx
    exact threeN_exclude_eight N S hS hs x hx

end Erdos650

#print axioms Erdos650.threeN_exclude_eight
#print axioms Erdos650.f3_nine
