import RealProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The normalization of teorth/optimizationproblems, constants/3b.md. -/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

def KakeyaBound (c : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A ×ˢ B →
    ((G.image (fun p => p.1-p.2)).card : ℝ) ≤
      ((max (max A.card B.card) (G.image (fun p => p.1+p.2)).card : ℕ) : ℝ) ^ c

theorem kakeya_iff {c : ℝ} (hc : 0 < c) : KakeyaBound c ↔ SumDiff ℝ c := by
  rw [real_form,and_iff_right hc]
  constructor
  · intro h G r hd ha hb hs
    have ne : G.Nonempty := Nonempty.of_image (card_pos.mp (by omega :
      0 < (G.image (fun p => p.1-p.2)).card))
    have rp : (0:ℝ) < r := by
      have := card_pos.mpr (ne.image Prod.fst)
      exact_mod_cast (show 0 < r by omega)
    have sub : G ⊆ G.image Prod.fst ×ˢ G.image Prod.snd := by
      intro p hp
      exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,mem_image_of_mem Prod.snd hp⟩
    have le := h _ _ _ sub
    rw [← log_rpow rp,log_le_log_iff (by positivity) (rpow_pos_of_pos rp _)]
    exact le.trans (rpow_le_rpow (by positivity)
      (by exact_mod_cast max_le (max_le ha hb) hs) hc.le)
  · intro h A B G sub
    let r := max (max A.card B.card) (G.image (fun p => p.1+p.2)).card
    let d := (G.image (fun p => p.1-p.2)).card
    change (d:ℝ) ≤ (r:ℝ)^c
    by_cases dz : d = 0
    · rw [dz,Nat.cast_zero]
      exact rpow_nonneg (by positivity) _
    have ne : G.Nonempty := Nonempty.of_image (card_pos.mp (Nat.pos_of_ne_zero dz))
    have ha : (G.image Prod.fst).card ≤ r := by
      apply le_trans _ ((le_max_left A.card B.card).trans (le_max_left _ _))
      exact card_le_card (image_subset_iff.mpr (fun p hp => (mem_product.mp (sub hp)).1))
    have hb : (G.image Prod.snd).card ≤ r := by
      apply le_trans _ ((le_max_right A.card B.card).trans (le_max_left _ _))
      exact card_le_card (image_subset_iff.mpr (fun p hp => (mem_product.mp (sub hp)).2))
    have rp : (1:ℝ) ≤ r := by
      have := card_pos.mpr (ne.image Prod.fst)
      exact_mod_cast (show 1 ≤ r by omega)
    by_cases big : 2 ≤ d
    · have p : (0:ℝ) < r := by linarith
      rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos p _), log_rpow p]
      exact h G r big ha hb (le_max_right _ _)
    exact le_trans (by exact_mod_cast (show d ≤ 1 by omega)) (one_le_rpow rp hc.le)

/-- The exact real sum-difference inequality and every finite signed
matching bound are equivalent, with no loss of constants. -/
theorem kakeya_iff_matching {c : ℝ} (hc : 0 < c) :
    KakeyaBound c ↔ ∀ m : ℕ, 2 ≤ m →
      ((2*m-1 : ℕ) : ℝ) ^ (1/c) ≤ (f3 m : ℝ) := by
  rw [kakeya_iff hc,real_sumDiff_iff_matching hc]
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  have h : (1:ℝ) < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*m-1 by omega)
  have p : (0:ℝ) < ((2*m-1 : ℕ) : ℝ) := by linarith
  have q : (0:ℝ) < f3 m := by
    have := K_pos (show 0 < m-1 by omega)
    have := kit_pred_le_f3 m
    exact_mod_cast (show 0 < f3 m by omega)
  rw [le_div_iff₀ (log_pos h),← log_rpow p,log_le_log_iff (rpow_pos_of_pos p _) q]

theorem kakeya_matching :
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto (fun m : ℕ => log (f3 m) / log m) Filter.atTop (nhds α) ∧
      IsLeast {c : ℝ | 0 < c ∧ KakeyaBound c} (1/α) ∧
      ∀ m : ℕ, 2 ≤ m → ((2*m-1 : ℕ) : ℝ) ^ α ≤ (f3 m : ℝ) := by
  obtain ⟨α,p,lim,best⟩ := real_matching_duality
  have hc := one_div_pos.mpr p
  have bound := (kakeya_iff hc).mpr best.1
  refine ⟨α,p,lim,⟨⟨hc,bound⟩,fun c h => best.2 ((kakeya_iff h.1).mp h.2)⟩,?_⟩
  simpa only [one_div_one_div] using (kakeya_iff_matching hc).mp bound

end Erdos650Three
#print axioms Erdos650Three.kakeya_iff
#print axioms Erdos650Three.kakeya_iff_matching
#print axioms Erdos650Three.kakeya_matching
