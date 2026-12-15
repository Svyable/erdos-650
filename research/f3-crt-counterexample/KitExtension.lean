import KitSmall
import KitLowerApex
import Mathlib.Data.Finset.Max

/-!
# Progression kits and strict open 3N matching

An existing kit can absorb a new difference at a cost of at most one point.
In each nontrivial Hall subfamily we discard its largest label. All remaining
labels have three consecutive multiples in the window. Enlarging this kit to
m−1 differences costs at most one point per label outside the subfamily.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Erdos650Projection

/-- Double the largest difference. Its old endpoints become the first two
terms of the new progression. -/
theorem K_succ_le {m : ℕ} (hm : 0 < m) : K (m+1) ≤ K m + 1 := by
  obtain ⟨A, ⟨D,p,hD,hp⟩, hA⟩ := K_hit m
  have hn : D.Nonempty := card_pos.mp (by omega)
  let d := D.max' hn
  have hd : d ∈ D := D.max'_mem hn
  obtain ⟨hpos,h₀,_,h₂⟩ := hp d hd
  have hnew : 2*d ∉ D := by
    intro h
    have hle : 2*d ≤ d := D.le_max' _ h
    omega
  let B := insert (p d + 4*d) A
  let q := fun e : ℕ => if e = 2*d then p d else p e
  have hk : APKit (m+1) B := by
    refine ⟨insert (2*d) D, q, by rw [card_insert_of_notMem hnew,hD], ?_⟩
    intro e he
    rcases mem_insert.mp he with rfl | h
    · have hq : q (2*d) = p d := by simp only [q, if_pos rfl]
      rw [hq, show 2*(2*d) = 4*d by omega]
      exact ⟨by omega, mem_insert_of_mem h₀, mem_insert_of_mem h₂, mem_insert_self _ _⟩
    · have hne : e ≠ 2*d := by rintro rfl; exact hnew h
      have hq : q e = p e := by simp only [q, if_neg hne]
      rw [hq]
      obtain ⟨h₁,h₂',h₃,h₄⟩ := hp e h
      exact ⟨h₁, mem_insert_of_mem h₂', mem_insert_of_mem h₃, mem_insert_of_mem h₄⟩
  rw [← hA]
  exact (K_le_of_kit hk).trans (card_insert_le _ _)

/-- The overhead K(n)−n is nonincreasing from n=1, in additive form. -/
theorem K_extension {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    K m + n ≤ K n + m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have := K_succ_le (m := k) (by omega)
    omega

private theorem good_kit_extension (m r : ℕ) (hrm : r ≤ m)
    (hext : ∀ n : ℕ, 0 < n → n < m → r + n + 1 ≤ K n + m) : Good m r := by
  classical
  intro N A hAN hAc x hx
  let t (a : A) := kitActualMenu N x a
  have hx0 : 0 ≤ x := by linarith
  have hhall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card + (m-r) := by
    intro s
    by_cases hn : s.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp
    let S := s.image Subtype.val
    let T := s.biUnion t
    have hs : S.card = s.card := card_image_of_injective _ Subtype.val_injective
    have hsm : s.card ≤ m := by
      simpa [hAc] using Finset.card_le_univ s
    have hS : S.Nonempty := hn.image _
    let u := S.max' hS
    let D := S.erase u
    have hc : D.card + 1 = S.card := card_erase_add_one (S.max'_mem hS)
    change s.card ≤ T.card + (m-r)
    by_cases hD : 0 < D.card
    swap
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨hpos,hle⟩ := mem_Icc.mp (hAN a.property)
      have hp : 0 < a.val := hpos
      obtain ⟨h₁,h₂⟩ := Lower.first_bounds hx0 hp
      have h₃ : (a.val : ℝ) ≤ N := by exact_mod_cast hle
      have h₄ : 0 < (a.val : ℝ) := by exact_mod_cast hp
      have ht : 0 < T.card := card_pos.mpr ⟨Lower.first x a, mem_biUnion.mpr
        ⟨a,ha,mem_kitActualMenu.mpr ⟨⟨h₁,by linarith⟩,Lower.first_dvd x a⟩⟩⟩
      omega
    have hKB : K D.card ≤ T.card := by
      refine K_le_of_kit ⟨D, Lower.first x, rfl, ?_⟩
      intro a ha
      obtain ⟨hne,haS⟩ := mem_erase.mp ha
      have hlu : a ≤ u := S.le_max' a haS
      obtain ⟨b,hb,rfl⟩ := mem_image.mp haS
      have hp : 0 < b.val := (mem_Icc.mp (hAN b.property)).1
      have hlt : b.val < N := by
        have hu : u ∈ S := S.max'_mem hS
        obtain ⟨c,_,hcu⟩ := mem_image.mp hu
        have huN : u ≤ N := by
          rw [← hcu]
          exact (mem_Icc.mp (hAN c.property)).2
        exact lt_of_lt_of_le (lt_of_le_of_ne hlu hne) huN
      have hrow (j : ℕ) (hj : j < 3) :
          Lower.first x b.val + j*b.val ∈ T := by
        obtain ⟨hm,hd⟩ := Lower.first_three_mem hx0 hp hlt j hj
        exact mem_biUnion.mpr ⟨b,hb,mem_kitActualMenu.mpr ⟨hm,hd⟩⟩
      exact ⟨hp, by simpa using hrow 0 (by decide), by simpa using hrow 1 (by decide),
        hrow 2 (by decide)⟩
    have := hext D.card hD (by omega)
    omega
  obtain ⟨s, hs, g, hginj, hg⟩ := hall_deficiency_matching t (m-r) hhall
  have hsr : r ≤ s.card := by
    simp [hAc] at hs
    omega
  have hsr' : r ≤ Fintype.card s := by simpa using hsr
  let e : Fin r ↪ s := (Fin.castLEEmb hsr').trans (Fintype.equivFin s).symm.toEmbedding
  refine ⟨fun i => ((e i : A) : ℕ), fun i => g (e i), ?_, hginj.comp e.injective, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  · intro i
    exact (e i : A).property
  · intro i
    exact (mem_kitActualMenu.mp (hg (e i))).1
  · intro i
    exact (mem_kitActualMenu.mp (hg (e i))).2

private theorem f3_kit_extension (m r : ℕ) (hrm : r ≤ m)
    (hext : ∀ n : ℕ, 0 < n → n < m → r + n + 1 ≤ K n + m) : r ≤ f3 m := by
  apply le_csSup
  · refine ⟨m, ?_⟩
    intro r hr
    have hr' : Good m r := hr
    obtain ⟨a, b, ha, hb, hm, hi, hd⟩ :=
      hr' m (Finset.Icc 1 m) (by rfl) (by simp) 1 (by norm_num)
    let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i, hm i⟩
    have ha' : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
    have hc := Fintype.card_le_of_injective a' ha'
    simpa using hc
  · exact good_kit_extension m r hrm hext

/-- One endpoint label is the only possible loss in a Hall subfamily. -/
theorem kit_pred_le_f3 (m : ℕ) : min m (K (m-1)) ≤ f3 m := by
  apply f3_kit_extension m _ (min_le_left _ _)
  intro n hn hnm
  have := K_extension (m := m-1) hn (by omega)
  omega

theorem kit_sub_one_le_f3 (m : ℕ) : min m (K m - 1) ≤ f3 m := by
  apply f3_kit_extension m _ (min_le_left _ _)
  intro n hn hnm
  have := K_extension hn hnm.le
  omega

theorem K_le_f3_add_two (m : ℕ) : K m ≤ f3 m + 2 := by
  by_cases hm : m = 0
  · simp [hm, K_zero]
  have h1 := K_small_le 1 (by decide)
  have hle := K_extension (n := 1) (m := m) (by decide) (by omega)
  have hlo := kit_sub_one_le_f3 m
  omega

private theorem six_gap_kit : K 6 ≤ 7 := by
  apply le_trans (K_le_of_kit (A := {0,1,2,4,7,8,14}) ?_) (by decide)
  exact ⟨{1,2,3,4,6,7}, start67, by decide, by decide⟩

theorem K_le_succ_f3 {m : ℕ} (hm : 6 ≤ m) : K m ≤ f3 m + 1 := by
  have h6 := six_gap_kit
  have := K_extension (by decide : 0 < 6) hm
  have := kit_sub_one_le_f3 m
  omega

theorem K_pred_le_f3 {m : ℕ} (hm : 7 ≤ m) : K (m-1) ≤ f3 m := by
  have h6 := six_gap_kit
  have := K_extension (m := m-1) (by decide : 0 < 6) (by omega)
  have := kit_pred_le_f3 m
  omega

end Erdos650Three

#print axioms Erdos650Three.K_succ_le
#print axioms Erdos650Three.K_extension
#print axioms Erdos650Three.kit_pred_le_f3
#print axioms Erdos650Three.kit_sub_one_le_f3
#print axioms Erdos650Three.K_le_f3_add_two
#print axioms Erdos650Three.K_le_succ_f3
#print axioms Erdos650Three.K_pred_le_f3
