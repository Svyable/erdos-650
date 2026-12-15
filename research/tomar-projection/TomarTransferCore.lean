import WidthExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Exact bridge from a projection power inequality to open-window matching

The reusable transfer consumes a finite-set inequality as a mathematical premise.
The Tomar specialization discharges it in a separate module.
-/
set_option autoImplicit false

namespace Erdos650Three
open Finset Pointwise Real

/-- The reciprocal of the CL3B6SC projection constant. -/
noncomputable def tomarMatchingExponent : ℝ :=
  2619096017836492522862695316182077572 / 4785864240814563464816432634036471899

/-- A finite-set power inequality gives the exact reciprocal projection exponent. -/
theorem projection_bound_of_power (c : ℝ) (hcp : 0 < c)
    (powerBound : ∀ (A B : Finset ℤ) (P : Finset (ℤ × ℤ)), P ⊆ A ×ˢ B →
      ((P.image fun q => q.1 - q.2).card : ℝ) ≤
        (max (max (A.card : ℝ) (B.card : ℝ)) ((P.image fun q => q.1 + q.2).card : ℝ)) ^
          c) : ProjectionBound (1 / c) := by
  intro G r hm ha hb hc
  let A := G.image Prod.fst
  let B := G.image Prod.snd
  have hG : G ⊆ A ×ˢ B := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  have hne : G.Nonempty := by
    by_contra h
    have hnil := Finset.not_nonempty_iff_eq_empty.mp h
    simp [differences, hnil] at hm
  have hrc : 0 < r := (Finset.card_pos.mpr (hne.image Prod.fst)).trans_le ha
  have hr : 0 < (r : ℝ) := by exact_mod_cast hrc
  have ha' : (A.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast ha
  have hb' : (B.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hb
  have hc' : ((G.image (fun z => z.1 + z.2)).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hc
  have hD := powerBound A B G hG
  have hpow : ((differences G).card : ℝ) ≤ (r : ℝ) ^ c :=
    hD.trans (Real.rpow_le_rpow (by positivity) (max_le (max_le ha' hb') hc') hcp.le)
  have hm' : 1 < ((differences G).card : ℝ) := by
    exact_mod_cast (show 1 < (differences G).card by omega)
  have hlog := Real.log_le_log (by linarith : 0 < ((differences G).card : ℝ)) hpow
  rw [Real.log_rpow hr] at hlog
  rw [le_div_iff₀ (Real.log_pos hm')]
  have hh : Real.log ((differences G).card : ℝ) / c ≤ Real.log (r : ℝ) :=
    (div_le_iff₀ hcp).2 (by simpa [mul_comm] using hlog)
  simpa [div_eq_mul_inv, mul_comm] using hh

/-- The new certified lower exponent is strictly larger than the previous 6/11. -/
theorem tomar_strictly_improves : (6/11 : ℝ) < tomarMatchingExponent := by
  norm_num [tomarMatchingExponent]

/-- Express the certified logarithmic lower bound as a real power bound. -/
theorem signed_power_of_ratio {x : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (h : x ≤ Real.log (f3 m) / Real.log ((2*m-1 : ℕ) : ℝ)) :
    ((2*m-1 : ℕ) : ℝ) ^ x ≤ (f3 m : ℝ) := by
  have hb : 1 < ((2*m-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2*m-1 by omega)
  have hf : 0 < (f3 m : ℝ) := by
    have hp := K_pos (show 0 < m-1 by omega)
    have hle := kit_pred_le_f3 m
    have : 0 < f3 m := by omega
    exact_mod_cast this
  rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hb), ← Real.log_le_log_iff (Real.exp_pos _) hf,
    Real.log_exp]
  simpa [mul_comm] using (le_div_iff₀ (Real.log_pos hb)).mp h

/-- Transfer a valid projection exponent uniformly to every width at least three. -/
theorem width_power_of_projection {x c : ℝ} (hx : ProjectionBound x) (hc : 3 ≤ c)
    (m : ℕ) (hm : 2 ≤ m) :
    ((2*m-1 : ℕ) : ℝ) ^ x ≤ (widthRank c m : ℝ) := by
  have h := signed_power_of_ratio hm ((projection_iff_signed_matching x).mp hx m hm)
  exact h.trans (by exact_mod_cast f3_le_widthRank hc m)

#print axioms width_power_of_projection
#print axioms projection_bound_of_power
#print axioms signed_power_of_ratio
#print axioms tomar_strictly_improves

end Erdos650Three
