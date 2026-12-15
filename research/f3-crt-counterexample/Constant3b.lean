/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import ProjectionTransfer
import Fifteen
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Both numerical targets from the proposed Formal Conjectures constant 3b

Declarations copied with project-specific annotations and imports removed,
from google-deepmind/formal-conjectures PR 9087 at
133f6ae865ed8f2f4d6ee049aa8edc55d5b2e9bf. The exact value question remains open.
-/

namespace Constant3b
open Erdos650Three Finset Real



/-- The partial sum set `A +_G B = {a + b : (a, b) ∈ G}`. -/
noncomputable def partialSum (G : Finset (ℝ × ℝ)) : Finset ℝ :=
  G.image fun p => p.1 + p.2

/-- The partial difference set `A -_G B = {a - b : (a, b) ∈ G}`. -/
noncomputable def partialDiff (G : Finset (ℝ × ℝ)) : Finset ℝ :=
  G.image fun p => p.1 - p.2

/-- **Tao's Optimization Constant 3b / Kakeya-type sum-difference constant**: the least
exponent `c` such that `|A -_G B| ≤ max(|A|, |B|, |A +_G B|)^c` for all finite `A, B ⊆ ℝ`
and all `G ⊆ A × B`. -/
noncomputable def C3b : ℝ :=
  sInf {c : ℝ | ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A.product B →
    ((partialDiff G).card : ℝ) ≤
      (((max (max A.card B.card) (partialSum G).card : ℕ)) : ℝ) ^ c}


private def Works (c : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A.product B →
    ((partialDiff G).card : ℝ) ≤
    ((max (max A.card B.card) (partialSum G).card : ℕ) : ℝ) ^ c

private theorem positive_exponent {c : ℝ} (h : Works c) : 0 < c := by
  have t := h {0,1} {0} {(0,0),(1,0)} (by simp)
  simp [partialDiff,partialSum] at t
  by_contra! hc
  have := rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2) hc
  linarith

theorem sharp_exponent : C3b = 1/kitExponent := by
  have hp : 0 < kitExponent := lt_of_lt_of_le (by norm_num) kitExponent_ge
  change sInf {c | Works c} = _
  apply IsLeast.csInf_eq
  constructor
  · intro A B G h
    let r := max (max A.card B.card) (partialSum G).card
    let m := (partialDiff G).card
    change (m:ℝ) ≤ (r:ℝ) ^ (1/kitExponent)
    by_cases hz : m = 0
    · rw [hz,Nat.cast_zero]
      exact rpow_nonneg (by positivity) _
    have ne : G.Nonempty := Finset.Nonempty.of_image (show (partialDiff G).Nonempty from
      card_pos.mp (Nat.pos_of_ne_zero hz))
    have hx : (G.image Prod.fst).card ≤ r := by
      refine le_trans ?_ ((le_max_left A.card B.card).trans (le_max_left _ _))
      exact card_le_card (image_subset_iff.mpr (fun z hz => (mem_product.mp (h hz)).1))
    have hy : (G.image Prod.snd).card ≤ r := by
      refine le_trans ?_ ((le_max_right A.card B.card).trans (le_max_left _ _))
      exact card_le_card (image_subset_iff.mpr (fun z hz => (mem_product.mp (h hz)).2))
    have hr : 1 ≤ r := (card_pos.mpr (ne.image Prod.fst)).trans_le hx
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    by_cases hm : 2 ≤ m
    · have hl := ((group_projection_iff ℝ _).mpr (le_refl kitExponent)) G r hm hx hy
        (le_max_right _ _)
      have hlog := (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < m from hm)))).mp hl
      rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hr' _),log_rpow hr',one_div,
        le_inv_mul_iff₀ hp]
      exact hlog
    exact le_trans (by exact_mod_cast (show m ≤ 1 by omega))
      (one_le_rpow (by exact_mod_cast hr) (one_div_pos.mpr hp).le)
  intro c hc
  have hpos := positive_exponent hc
  have hproj : GroupProjectionBound ℝ (1/c) := by
    intro G r hm hx hy hs
    have hn : G.Nonempty := Finset.Nonempty.of_image (card_pos.mp (by omega :
      0 < (G.image (fun z => z.1-z.2)).card))
    have hr : (0:ℝ) < r := by exact_mod_cast (card_pos.mpr (hn.image Prod.fst)).trans_le hx
    have sub : G ⊆ G.image Prod.fst ×ˢ G.image Prod.snd := by
      intro z hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
    have hl := (hc _ _ _ sub).trans
      (rpow_le_rpow (by positivity)
        (show ((max (max (G.image Prod.fst).card (G.image Prod.snd).card)
          (partialSum G).card : ℕ) : ℝ) ≤ r by exact_mod_cast max_le (max_le hx hy) hs) hpos.le)
    have hd : (1:ℝ) < (partialDiff G).card := by exact_mod_cast hm
    have t := log_le_log (zero_lt_one.trans hd) hl
    rw [log_rpow hr] at t
    change 1/c ≤ log r / log (partialDiff G).card
    rw [div_le_div_iff₀ hpos (log_pos hd),one_mul,mul_comm (log r)]
    exact t
  have h := (group_projection_iff ℝ _).mp hproj
  rw [div_le_iff₀ hpos] at h
  rw [div_le_iff₀ hp,mul_comm]
  exact h

theorem c3b_fifteen :
    (177898884142069354980519388747728947511000857746831035126181630976374130109562518065864398249347 : ℝ) /
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < C3b := by
  rw [sharp_exponent,div_lt_div_iff₀ (by norm_num) (lt_of_lt_of_le (by norm_num) kitExponent_ge),
    one_mul,mul_comm]
  exact (lt_div_iff₀ (by norm_num)).mp Fifteen.fifteen_bound

theorem c3b_lower_bound : (1.77898884 : ℝ) ≤ C3b :=
  le_trans (by norm_num) c3b_fifteen.le

theorem c3b_upper_bound : C3b ≤ 11 / 6 := by
  rw [sharp_exponent,div_le_div_iff₀ (lt_of_lt_of_le (by norm_num) kitExponent_ge) (by norm_num)]
  linarith [kitExponent_ge]

end Constant3b

#print axioms Constant3b.sharp_exponent
#print axioms Constant3b.c3b_fifteen
#print axioms Constant3b.c3b_lower_bound
#print axioms Constant3b.c3b_upper_bound
