/-
Copyright 2025 The Formal Conjectures Authors.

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
import FiniteMatchingExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Signed three-term differences and strict open 3N matching

The definition below is from google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/1097.lean`. Both signs count, and zero
is excluded. For nonempty sets the diagonal restores exactly one value.
-/
set_option autoImplicit false
namespace Erdos1097

def CommonDifferencesThreeTermAP (A : Finset ℤ) : Set ℤ :=
  {d : ℤ | d ≠ 0 ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b - a = d ∧ c - b = d}

end Erdos1097

namespace Erdos650Three
open Finset Real Erdos1097

private theorem finite_diffs (A : Finset ℤ) : (CommonDifferencesThreeTermAP A).Finite := by
  refine ((A ×ˢ A).image (fun p => p.2 - p.1)).finite_toSet.subset ?_
  rintro d ⟨_,a,ha,b,hb,_,_,h,_⟩
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,h⟩

/-- Use the ordered endpoints of progressions, including the diagonal. -/
private theorem endpoint_count (A : Finset ℤ) (hA : A.Nonempty) :
    ∃ G : Finset (ℤ × ℤ),
      (differences G).card = (CommonDifferencesThreeTermAP A).ncard + 1 ∧
      (G.image Prod.fst).card ≤ A.card ∧
      (G.image Prod.snd).card ≤ A.card ∧
      (G.image (fun z => z.1 + z.2)).card ≤ A.card := by
  let G := (A ×ˢ A).filter (fun p => ∃ b ∈ A, p.1 + p.2 = 2*b)
  have hG : (↑(differences G) : Set ℤ) =
      (fun d : ℤ => 2*d) '' insert 0 (CommonDifferencesThreeTermAP A) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨c,a⟩,hp,rfl⟩ := mem_image.mp (show z ∈ differences G from hz)
      obtain ⟨hac,b,hb,h⟩ := mem_filter.mp hp
      obtain ⟨hc,ha⟩ := mem_product.mp hac
      dsimp only at *
      refine ⟨b-a,?_,by dsimp; omega⟩
      by_cases he : b-a = 0
      · exact Set.mem_insert_iff.mpr (.inl he)
      exact Set.mem_insert_of_mem _ ⟨he,a,ha,b,hb,c,hc,rfl,by omega⟩
    · rintro ⟨d,hd,rfl⟩
      rcases Set.mem_insert_iff.mp hd with rfl | ⟨_,a,ha,b,hb,c,hc,h₁,h₂⟩
      · obtain ⟨a,ha⟩ := hA
        exact mem_image.mpr ⟨(a,a),mem_filter.mpr
          ⟨mem_product.mpr ⟨ha,ha⟩,a,ha,by dsimp; omega⟩,by dsimp; omega⟩
      exact mem_image.mpr ⟨(c,a),mem_filter.mpr
        ⟨mem_product.mpr ⟨hc,ha⟩,b,hb,by dsimp; omega⟩,by dsimp; omega⟩
  refine ⟨G,?_,?_,?_,?_⟩
  · have h0 : 0 ∉ CommonDifferencesThreeTermAP A := fun h => h.1 rfl
    rw [← Set.ncard_coe_finset, hG, Set.ncard_image_of_injective _
      (by intro a b h; dsimp at h; omega), Set.ncard_insert_of_notMem h0 (finite_diffs A)]
  · exact card_le_card (image_subset_iff.mpr fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).1)
  · exact card_le_card (image_subset_iff.mpr fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).2)
  · refine (card_le_card (t := A.image (fun b => 2*b)) (image_subset_iff.mpr ?_)).trans
      card_image_le
    intro p hp
    obtain ⟨b,hb,he⟩ := (mem_filter.mp hp).2
    exact mem_image.mpr ⟨b,hb,he.symm⟩

/-- Any progression kit realizes its positive steps among the signed differences. -/
private theorem kit_diffs {n : ℕ} {T : Finset ℕ} (hT : APKit n T) :
    n ≤ (CommonDifferencesThreeTermAP (T.image Nat.cast)).ncard := by
  obtain ⟨D,p,hD,hp⟩ := hT
  have hs : (↑(D.image (Nat.cast : ℕ → ℤ)) : Set ℤ) ⊆
      CommonDifferencesThreeTermAP (T.image Nat.cast) := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (show z ∈ D.image Nat.cast from hz)
    obtain ⟨h,h₁,h₂,h₃⟩ := hp d hd
    exact ⟨by omega,_,mem_image_of_mem _ h₁,_,mem_image_of_mem _ h₂,_,
      mem_image_of_mem _ h₃,by omega,by omega⟩
  have hl := Set.ncard_le_ncard hs (finite_diffs _)
  rwa [Set.ncard_coe_finset,card_image_of_injective _ Nat.cast_injective,hD] at hl

/-- The bound at the exact exponent holds on each nonempty integer set.
The extra value in the logarithm is the zero difference. -/
theorem projection_iff_common_differences (x : ℝ) :
    ProjectionBound x ↔ ∀ A : Finset ℤ, A.Nonempty →
      x * log ((CommonDifferencesThreeTermAP A).ncard + (1 : ℝ)) ≤ log A.card := by
  constructor
  · intro h A ha
    obtain ⟨G,he,h₁,h₂,h₃⟩ := endpoint_count A ha
    have e : ((differences G).card : ℝ) =
        (CommonDifferencesThreeTermAP A).ncard + (1 : ℝ) := by exact_mod_cast he
    rw [← e]
    by_cases hd : 2 ≤ (differences G).card
    · have hp : (1:ℝ) < (differences G).card := by exact_mod_cast hd
      exact (le_div_iff₀ (log_pos hp)).mp (h G A.card hd h₁ h₂ h₃)
    rw [show (differences G).card = 1 by omega,Nat.cast_one,log_one,mul_zero]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ A.card from card_pos.mpr ha))
  intro h
  apply (projection_iff x).mpr
  by_cases hx : 0 ≤ x
  swap
  · linarith [kitExponent_ge]
  unfold kitExponent
  refine le_csInf ⟨_,2,le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  obtain ⟨T,hT,ht⟩ := K_hit n
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have ht' : T.Nonempty := card_pos.mp (ht.symm ▸ K_pos (by omega))
  have hu := h _ (ht'.image (Nat.cast : ℕ → ℤ))
  rw [card_image_of_injective _ Nat.cast_injective,ht] at hu
  refine (le_div_iff₀ (log_pos hp)).mpr ((mul_le_mul_of_nonneg_left
    (log_le_log (by linarith : (0:ℝ) < n) ?_) hx).trans hu)
  exact le_trans (by exact_mod_cast kit_diffs hT) (le_add_of_nonneg_right zero_le_one)

/-- Tensor the projection data. The factor three for the three positions
and the given Big-O constant disappear after dividing by the tensor degree. -/
private theorem projection_of_common_differences {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ A : Finset ℤ, (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ c) :
    ProjectionBound (1 / c) := by
  intro G r hm ha hb hs
  let m := (differences G).card
  have hn : (differences G).Nonempty := card_pos.mp (by omega)
  obtain ⟨H⟩ := digitKit_of_projections G r hn ha hb hs
  have rp : (0 : ℝ) < r := by
    exact_mod_cast (card_pos.mpr ((Finset.Nonempty.of_image hn).image Prod.fst)).trans_le ha
  have mp : (1 : ℝ) < m := by exact_mod_cast hm
  change 1 / c ≤ log r / log m
  rw [div_le_div_iff₀ hc (log_pos mp),one_mul]
  by_contra! hlt
  have hd := sub_pos.mpr hlt
  obtain ⟨k,hk⟩ := exists_nat_gt ((log C + c * log 3) / (log m - log r * c))
  obtain ⟨T,hT,ht⟩ := K_hit (m^k)
  have h1 : (m:ℝ)^k ≤ C * (T.card : ℝ) ^ c := by
    have h' := h (T.image Nat.cast)
    rw [card_image_of_injective _ Nat.cast_injective] at h'
    exact le_trans (by exact_mod_cast kit_diffs hT) h'
  have h2 : (T.card : ℝ) ≤ 3 * (r:ℝ)^k := by rw [ht]; exact_mod_cast H.power k
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h2 hc.le) hC.le)
  have mp' : (0:ℝ) < m := by linarith
  have h4 := log_le_log (by positivity) h3
  rw [log_pow, log_mul hC.ne' (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity), log_pow] at h4
  have := (div_lt_iff₀ hd).mp hk
  linarith

/-- An arbitrary positive constant in the progression count is equivalent
to the finite projection bound with constant one. -/
theorem common_differences_iff_projection {c : ℝ} (hc : 0 < c) :
    (∃ C > (0 : ℝ), ∀ A : Finset ℤ,
      (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ c) ↔
    ProjectionBound (1 / c) := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact projection_of_common_differences hc hC h
  intro h
  refine ⟨1,one_pos,?_⟩
  intro A
  rw [one_mul]
  by_cases ha : A.Nonempty
  · have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
    have hu := (projection_iff_common_differences _).mp h A ha
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc, mul_comm _ c, ← log_rpow hp,
      log_le_log_iff (by positivity) (rpow_pos_of_pos hp _)] at hu
    exact (le_add_of_nonneg_right zero_le_one).trans hu
  rw [not_nonempty_iff_eq_empty.mp ha]
  have he : CommonDifferencesThreeTermAP ∅ = ∅ := by
    ext d
    simp [CommonDifferencesThreeTermAP]
  rw [he,Set.ncard_empty,Nat.cast_zero]
  exact rpow_nonneg (by positivity) _

/-- The Big-O question for nonzero signed differences is exactly the
family of finite matching guarantees at the reciprocal exponent. -/
theorem common_differences_iff_matching {c : ℝ} (hc : 0 < c) :
    (∃ C > (0 : ℝ), ∀ A : Finset ℤ,
      (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ c) ↔
    ∀ m : ℕ, 2 ≤ m → ((2*m-1 : ℕ) : ℝ) ^ (1/c) ≤ (f3 m : ℝ) := by
  rw [common_differences_iff_projection hc, projection_iff_signed_matching]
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

end Erdos650Three

namespace Erdos1097
open Erdos650Three

/-- The original negative result follows from the twenty-gap digit kit. -/
theorem erdos_1097 : ¬ ∃ C > (0 : ℝ), ∀ (A : Finset ℤ),
    (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ (3 / 2 : ℝ) := by
  rw [common_differences_iff_projection (by norm_num : (0 : ℝ) < 3 / 2),projection_iff]
  linarith [f3_growth.2.2.2]

end Erdos1097

#print axioms Erdos650Three.projection_iff_common_differences
#print axioms Erdos650Three.common_differences_iff_projection
#print axioms Erdos650Three.common_differences_iff_matching
#print axioms Erdos1097.erdos_1097
