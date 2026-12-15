import Fresh
import DefectPower
import ProjectionTransfer

/-!
# Quantitative nonattainment for the three-projection exponent

Let m be the number of differences and r an upper bound for all three
projections. In N positions allow exactly one fresh difference, preserving
the first coordinates and sums. Take the product with the transposed pattern.
The new difference count gains N² while the worst projection gains only N.
Taking N = 2m⁶ and using α ≥ 6/11 gives a uniform positive finite-size gap.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Real

private theorem amplify (G : Finset (ℤ × ℤ)) (r : ℕ)
    (hm : 2 ≤ (differences G).card) (hr : r < (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1 + z.2)).card ≤ r) (n : ℕ) (hN : r ≤ n+1) :
    ∃ J : Finset (ℤ × ℤ),
      (differences J).card = ((n+1)*(differences G).card^n)^2 ∧
      (J.image Prod.fst).card ≤ (n+1)*r^(2*n+1) ∧
      (J.image Prod.snd).card ≤ (n+1)*r^(2*n+1) ∧
      (J.image (fun z => z.1+z.2)).card ≤ (n+1)*r^(2*n+1) := by
  obtain ⟨F,hF,h1,h2,h3,a,b,ha,hb,hd⟩ := fresh_pair G r hr hx hy hs
  obtain ⟨H,hH,h4,h5,h6⟩ := defect_power F r (by omega) h1 h2 h3 a b ha hb hd n
  obtain ⟨J,hJ,h7,h8,h9⟩ := projection_square H
  have hmul : (H.image Prod.fst).card * (H.image Prod.snd).card ≤ (n+1)*r^(2*n+1) := by
    refine (Nat.mul_le_mul h4 h5).trans (le_of_eq ?_)
    rw [show 2*n+1 = n+1+n by omega,pow_add]
    ring
  refine ⟨J,by rw [hJ,hH,hF],h7.trans hmul,h8.trans hmul,?_⟩
  refine (h9.trans (Nat.pow_le_pow_left h6 2)).trans ?_
  rw [← pow_mul,show (n+1)*2 = 2*n+1+1 by omega,pow_succ', Nat.mul_comm r]
  exact (Nat.mul_le_mul_left _ hN).trans (Nat.mul_comm _ _).le

private theorem large_gap (G : Finset (ℤ × ℤ)) (r : ℕ)
    (hm : 2 ≤ (differences G).card) (hr : r < (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1 + z.2)).card ≤ r) :
    log 2 ≤ 11 * (4*((differences G).card : ℝ)^6 - 1) *
      (log r - kitExponent * log (differences G).card) := by
  let m := (differences G).card
  let n := 2*m^6-1
  have hpow : m ≤ m^6 := by
    simpa using (Nat.pow_le_pow_right (show 0 < m by omega) (show 1 ≤ 6 by decide))
  have hN : n+1 = 2*m^6 := by unfold n; omega
  have hrp : 0 < r := by
    have hn : G.Nonempty := Nonempty.of_image (card_pos.mp (by omega : 0 < (differences G).card))
    exact (card_pos.mpr (hn.image Prod.fst)).trans_le hx
  obtain ⟨J,hJ,hx',hy',hs'⟩ := amplify G r hm hr hx hy hs n (by omega)
  have hj : 2 ≤ (differences J).card := by
    rw [hJ, hN]
    have hpos : 0 < m^n := Nat.pow_pos (by omega)
    have hprod : 2 ≤ (2*m^6)*m^n := (show 2 ≤ 2*m^6 by omega).trans
      (Nat.le_mul_of_pos_right _ hpos)
    exact (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left hprod 2)
  have hl := (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < (differences J).card from hj)))).mp
    (optimal_projection J _ hj hx' hy' hs')
  change (differences J).card = ((n+1)*m^n)^2 at hJ
  rw [hJ] at hl
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hm0 : (0:ℝ) < m := by linarith
  have hn : (n:ℝ)+1 = 2*(m:ℝ)^6 := by exact_mod_cast hN
  push_cast at hl
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow,hn,log_mul (by norm_num) (by positivity),
    log_pow] at hl
  norm_num at hl
  have hn' : (n:ℝ) = 2*(m:ℝ)^6-1 := by linarith
  rw [hn'] at hl
  have h2 := mul_le_mul_of_nonneg_right kitExponent_ge (log_pos (by norm_num : (1:ℝ)<2)).le
  have h3 := mul_le_mul_of_nonneg_right kitExponent_ge (log_pos hm').le
  change log 2 ≤ 11 * (4*(m:ℝ)^6 - 1) * (log r - kitExponent * log m)
  linarith only [hl,h2,h3]

/-- The bound at the true exponent has slack at every finite size. -/
theorem projection_gap (G : Finset (ℤ × ℤ)) (r : ℕ)
    (hm : 2 ≤ (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1+z.2)).card ≤ r) :
    log 2 ≤ 11 * (4*((differences G).card : ℝ)^6 - 1) *
      (log r - kitExponent * log (differences G).card) := by
  rcases lt_or_ge r (differences G).card with h | h
  · exact large_gap G r hm h hx hy hs
  have hm' : (2:ℝ) ≤ (differences G).card := by exact_mod_cast hm
  have hr := log_le_log (by positivity) (show ((differences G).card : ℝ) ≤ r by exact_mod_cast h)
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) hm'
  have h0 := log_pos (by norm_num : (1:ℝ) < 2)
  have hp : (1:ℝ) ≤ ((differences G).card:ℝ)^6 := one_le_pow₀ (by linarith)
  have ht := mul_le_mul_of_nonneg_right f3_growth.2.2.2.le (h0.trans_le hl).le
  refine le_trans (b := 3*(log r - kitExponent * log (differences G).card)) ?_ ?_
  · linarith
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by linarith)

theorem strict_projection (G : Finset (ℤ × ℤ)) (r : ℕ)
    (hm : 2 ≤ (differences G).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1 + z.2)).card ≤ r) :
    kitExponent < log r / log (differences G).card := by
  have hm' : (1:ℝ) < (differences G).card := by exact_mod_cast (show 1 < (differences G).card from hm)
  have hp : (1:ℝ) ≤ ((differences G).card:ℝ)^6 := one_le_pow₀ hm'.le
  have hv := (log_pos (by norm_num : (1:ℝ)<2)).trans_le (projection_gap G r hm hx hy hs)
  apply (lt_div_iff₀ (log_pos hm')).mpr
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hp]) (sub_nonpos.mpr h))) hv

theorem group_projection_gap {A : Type*} [AddCommGroup A] [DecidableEq A]
    [IsAddTorsionFree A] (G : Finset (A × A)) (r : ℕ)
    (hm : 2 ≤ (G.image (fun z => z.1-z.2)).card)
    (hx : (G.image Prod.fst).card ≤ r) (hy : (G.image Prod.snd).card ≤ r)
    (hs : (G.image (fun z => z.1+z.2)).card ≤ r) :
    log 2 ≤ 11 * (4*((G.image (fun z => z.1-z.2)).card : ℝ)^6 - 1) *
      (log r - kitExponent * log (G.image (fun z => z.1-z.2)).card) := by
  obtain ⟨H,he⟩ := realize_integer G
  simp only [projectionSizes, Prod.mk.injEq] at he
  rw [← he.2.2.2]
  exact projection_gap H r (hm.trans he.2.2.2.ge) (he.1.le.trans hx)
    (he.2.1.le.trans hy) (he.2.2.1.le.trans hs)

end Erdos650Three
#print axioms Erdos650Three.projection_gap
#print axioms Erdos650Three.strict_projection
#print axioms Erdos650Three.group_projection_gap
