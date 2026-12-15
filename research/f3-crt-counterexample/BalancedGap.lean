import Nonattainment

/-!
# A finite gap in terms of projection size

Balance the one-defect construction by tensoring with a horizontal segment.
This replaces the sixth power of the difference count by the sixth power
of the projection budget, with a smaller leading coefficient.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

private theorem segment (k : ℕ) :
    ∃ F : Finset (ℤ × ℤ), (differences F).card = k ∧
      (F.image Prod.fst).card ≤ k ∧ (F.image Prod.snd).card ≤ 1 ∧
      (F.image (fun z => z.1+z.2)).card ≤ k := by
  let F := (range k).image fun i : ℕ => ((i:ℤ), (0:ℤ))
  have hf : F.card ≤ k := card_image_le.trans (card_range k).le
  refine ⟨F, ?_, card_image_le.trans hf, ?_, card_image_le.trans hf⟩
  · simp only [differences,F,image_image,Function.comp_def,sub_zero]
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  · apply le_trans (b := ({(0:ℤ)} : Finset ℤ).card) _ (card_singleton _).le
    apply card_le_card
    unfold F
    rw [image_image]
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_singleton_self _

private theorem balanced (G : Finset (ℤ × ℤ)) (r : ℕ)
    (hm : 2 ≤ (differences G).card) (hr : r < (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1+z.2)).card ≤ r)
    (k n : ℕ) (he : n+1 = r*k) :
    ∃ J : Finset (ℤ × ℤ),
      (differences J).card = (r*k)*(differences G).card^n*k ∧
      (J.image Prod.fst).card ≤ r^(n+1)*k ∧
      (J.image Prod.snd).card ≤ r^(n+1)*k ∧
      (J.image (fun z => z.1+z.2)).card ≤ r^(n+1)*k := by
  obtain ⟨F,hF,h1,h2,h3,a,b,ha,hb,hd⟩ := fresh_pair G r hr hx hy hs
  obtain ⟨H,hH,h4,h5,h6⟩ := defect_power F r (by omega) h1 h2 h3 a b ha hb hd n
  obtain ⟨L,hL,lx,ly,ls⟩ := segment k
  obtain ⟨J,hJ,jx,jy,js⟩ := projection_tensor H L
  refine ⟨J,by rw [hJ,hH,hF,hL,he],jx.trans (Nat.mul_le_mul h4 lx),
    jy.trans ((Nat.mul_le_mul h5 ly).trans ?_),js.trans (Nat.mul_le_mul h6 ls)⟩
  rw [pow_succ,he]
  exact le_of_eq (by ring)

private theorem budget_small (G : Finset (ℤ × ℤ)) (r : ℕ)
    (hm : 2 ≤ (differences G).card) (hr : r < (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1+z.2)).card ≤ r) :
    log 2 ≤ 11 * (2*(r:ℝ)^6 - 1) *
      (log r - kitExponent * log (differences G).card) := by
  have hrp : 0 < r := by
    have hn : G.Nonempty := Nonempty.of_image (card_pos.mp (by omega : 0 < (differences G).card))
    exact (card_pos.mpr (hn.image Prod.fst)).trans_le hx
  let n := 2*r^6-1
  have hn : n+1 = 2*r^6 := by
    have : 0 < r^6 := by positivity
    unfold n
    omega
  have he : n+1 = r*(2*r^5) := by rw [hn]; ring
  obtain ⟨J,hJ,jx,jy,js⟩ := balanced G r hm hr hx hy hs _ n he
  have hj : 2 ≤ (differences J).card := by
    rw [hJ,← he,hn]
    have hp : 0 < r^6 := by positivity
    exact ((show 2 ≤ 2*r^6 by omega).trans (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by omega)))).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hl := (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < (differences J).card from hj)))).mp
    (optimal_projection J _ hj jx jy js)
  have hm0 : (0:ℝ) < (differences G).card := by exact_mod_cast (show 0 < (differences G).card by omega)
  rw [hJ] at hl
  push_cast at hl
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow, log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity), log_pow] at hl
  push_cast at hl
  have hh : (n:ℝ)+1 = 2*(r:ℝ)^6 := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_right kitExponent_ge (log_pos (by norm_num : (1:ℝ)<2)).le
  have h3 := mul_le_mul_of_nonneg_right kitExponent_ge
    (log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hrp))
  rw [← hh,add_sub_cancel_right]
  linarith only [hl,h2,h3]

theorem projection_budget_gap {A : Type*} [AddCommGroup A] [DecidableEq A]
    [IsAddTorsionFree A] (G : Finset (A × A)) (r : ℕ)
    (hm : 2 ≤ (G.image (fun z => z.1-z.2)).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1+z.2)).card ≤ r) :
    log 2 ≤ 11 * (2*(r:ℝ)^6 - 1) *
      (log r - kitExponent * log (G.image (fun z => z.1-z.2)).card) := by
  obtain ⟨H,he⟩ := realize_integer G
  simp only [projectionSizes, Prod.mk.injEq] at he
  rw [← he.2.2.2]
  have hm' := hm.trans he.2.2.2.ge
  rcases lt_or_ge r (differences H).card with h | h
  · exact budget_small H r hm' h (he.1.le.trans hx) (he.2.1.le.trans hy) (he.2.2.1.le.trans hs)
  have hm2 : (2:ℝ) ≤ (differences H).card := by exact_mod_cast hm'
  have hr : ((differences H).card : ℝ) ≤ r := by exact_mod_cast h
  have hl := log_le_log (by positivity) hr
  have ht := log_le_log (by norm_num : (0:ℝ) < 2) hm2
  have h0 := log_pos (by norm_num : (1:ℝ) < 2)
  have hp : (1:ℝ) ≤ (r:ℝ)^6 := one_le_pow₀ (by linarith)
  have hu := mul_le_mul_of_nonneg_right f3_growth.2.2.2.le (h0.trans_le ht).le
  refine le_trans (b := 3*(log r - kitExponent * log (differences H).card)) ?_ ?_
  · linarith
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by linarith)

end Erdos650Three
#print axioms Erdos650Three.projection_budget_gap
