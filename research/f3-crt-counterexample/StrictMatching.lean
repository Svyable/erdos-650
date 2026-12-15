import FiniteMatchingExponent
import Nonattainment

/-!
# Strict finite matching at the limiting exponent

Nonattainment for projections propagates to every finite matching size
by the two orientations of the gaps in a minimum kit.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

theorem strict_matching
    {m : ℕ} (hm : 2 ≤ m) :
    kitExponent < log (f3 m) / log ((2*m-1 : ℕ) : ℝ) := by
  have hm' := kit_pred_le_f3 m
  rcases le_total m (K (m-1)) with hle | hle
  · rw [min_eq_left hle] at hm'
    have hp : 1 < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*m-1 by omega)
    exact lt_of_lt_of_le (strict_full_ratio hm) (div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hm'))
      (log_pos hp).le)
  · rw [min_eq_right hle] at hm'
    obtain ⟨G,hG,hx,hy,hs⟩ := signed_kit_projections (show 0 < m-1 by omega)
    have hg : (differences G).card = 2*m-1 := by omega
    rw [← hg]
    exact strict_projection G (f3 m) (by omega) (hx.trans hm') (hy.trans hm') (hs.trans hm')

/-- No finite range of matching sizes suffices. Each cutoff admits an exponent
strictly above the limit, refuted at a larger matching size. -/
theorem matching_cutoff (M : ℕ) :
    ∃ x : ℝ, kitExponent < x ∧
      (∀ m : ℕ, 2 ≤ m → m ≤ M → x ≤ log (f3 m) / log ((2*m-1 : ℕ) : ℝ)) ∧
      ∃ m : ℕ, M < m ∧ 2 ≤ m ∧ log (f3 m) / log ((2*m-1 : ℕ) : ℝ) < x := by
  let q (m : ℕ) := log (f3 m) / log ((2*m-1 : ℕ) : ℝ)
  let S := Icc 2 (max M 2)
  have hs : S.Nonempty := ⟨2, mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S q hs
  have hx : kitExponent < q i := strict_matching (mem_Icc.mp hi).1
  have hsmall (m : ℕ) (hm : 2 ≤ m) (h : m ≤ M) : q i ≤ q m :=
    hmin m (mem_Icc.mpr ⟨hm,h.trans (le_max_left _ _)⟩)
  refine ⟨q i,hx,hsmall,?_⟩
  by_contra! hn
  apply hx.not_ge
  apply (projection_iff (q i)).mp
  apply (projection_iff_signed_matching (q i)).mpr
  intro m hm
  rcases le_or_gt m M with h | h
  · exact hsmall m hm h
  · exact hn m h hm

private theorem full_slack {m : ℕ} (hm : 2 ≤ m) (hfull : m ≤ f3 m) :
    log 2 ≤ 11 * (4*((2*m-1 : ℕ) : ℝ)^6 - 1) *
      (log (f3 m) - kitExponent * log ((2*m-1 : ℕ) : ℝ)) := by
  have h : (2*m-1)^5 ≤ m^8 := by
    by_cases h4 : 4 ≤ m
    · calc
        _ ≤ (2*m)^5 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = 2^5*m^5 := mul_pow _ _ _
        _ ≤ m^3*m^5 := Nat.mul_le_mul_right _ ((by decide : 2^5 ≤ 4^3).trans
          (Nat.pow_le_pow_left h4 3))
        _ = m^8 := by ring
    · rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> decide
  have hp : 2 ≤ ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2*m-1 by omega)
  have he : ((2*m-1 : ℕ) : ℝ)^5 ≤ (m : ℝ)^8 := by exact_mod_cast h
  have hu := log_le_log (by positivity) he
  rw [log_pow,log_pow] at hu
  norm_num at hu
  have h0 := log_pos (by norm_num : (1:ℝ)<2)
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) hp
  have h2 := mul_le_mul_of_nonneg_right f3_growth.2.2.2.le (h0.trans_le h1).le
  have hl : log m ≤ log (f3 m) :=
    log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hfull)
  have hp6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp 6
  refine le_trans (b := 40 * (log (f3 m) - kitExponent * log ((2*m-1 : ℕ) : ℝ))) ?_ ?_
  · linarith only [hu,h1,h2,hl]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp6]) (by linarith only [hu,h0,h1,h2,hl])

theorem matching_gap
    {m : ℕ} (hm : 2 ≤ m) :
    log 2 ≤ 11 * (4*((2*m-1 : ℕ) : ℝ)^6 - 1) *
      (log (f3 m) - kitExponent * log ((2*m-1 : ℕ) : ℝ)) := by
  have hm' := kit_pred_le_f3 m
  rcases le_total m (K (m-1)) with hle | hle
  · rw [min_eq_left hle] at hm'
    exact full_slack hm hm'
  · rw [min_eq_right hle] at hm'
    obtain ⟨G,hG,hx,hy,hs⟩ := signed_kit_projections (show 0 < m-1 by omega)
    have hg : (differences G).card = 2*m-1 := by omega
    rw [← hg]
    exact projection_gap G (f3 m) (by omega) (hx.trans hm') (hy.trans hm') (hs.trans hm')


theorem kit_gap {n : ℕ} (hn : 0 < n) :
    log 2 ≤ 11 * (4*((2*n+1 : ℕ) : ℝ)^6 - 1) *
      (log (K n) - kitExponent * log ((2*n+1 : ℕ) : ℝ)) := by
  obtain ⟨G,hG,hx,hy,hs⟩ := signed_kit_projections hn
  rw [← hG]
  exact projection_gap G (K n) (by omega) hx hy hs

end Erdos650Three

#print axioms Erdos650Three.signed_kit_projections
#print axioms Erdos650Three.strict_full_ratio
#print axioms Erdos650Three.strict_matching
#print axioms Erdos650Three.matching_cutoff
#print axioms Erdos650Three.matching_gap
#print axioms Erdos650Three.kit_gap
