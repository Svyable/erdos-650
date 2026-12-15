import ProjectionExponent
import KitExtension

/-!
# The optimal projection bound from finite matching ranks

All signed finite matching inequalities are equivalent to the three-projection
inequality at exactly the same exponent. In particular, the limiting exponent
is valid without losses at every finite size m ≥ 2.
-/
set_option autoImplicit false
namespace Erdos650Three
open Finset Filter Real

/-- Encode both orientations of every gap of an optimal kit and add the diagonal. -/
theorem signed_kit_projections {n : ℕ} (hn : 0 < n) :
    ∃ G : Finset (ℤ × ℤ), (differences G).card = 2*n+1 ∧
      (G.image Prod.fst).card ≤ K n ∧ (G.image Prod.snd).card ≤ K n ∧
      (G.image (fun z => z.1 + z.2)).card ≤ K n := by
  obtain ⟨T,⟨D,p,hD,hp⟩,hT⟩ := K_hit n
  have ht : T.Nonempty := card_pos.mp (hT.symm ▸ K_pos hn)
  obtain ⟨t,ht⟩ := ht
  let P := D.image (fun a : ℕ => (a : ℤ))
  let Q := D.image (fun a : ℕ => -(a : ℤ))
  let E := insert (0 : ℤ) (P ∪ Q)
  have hP : ∀ z ∈ P, 0 < z := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact_mod_cast (hp a ha).1
  have hQ : ∀ z ∈ Q, z < 0 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have := (hp a ha).1
    omega
  have hd : Disjoint P Q := disjoint_left.mpr fun z hz h => lt_asymm (hP z hz) (hQ z h)
  have he0 : (0 : ℤ) ∉ P ∪ Q := by
    intro h
    rcases mem_union.mp h with h | h
    · exact lt_irrefl _ (hP _ h)
    · exact lt_irrefl _ (hQ _ h)
  have he : E.card = 2*D.card+1 := by
    have hc : P.card = D.card := card_image_of_injective _ (by intro a b h; dsimp at h; omega)
    have hc' : Q.card = D.card := card_image_of_injective _ (by intro a b h; dsimp at h; omega)
    rw [show E = insert 0 (P ∪ Q) from rfl,card_insert_of_notMem he0,
      card_union_of_disjoint hd,hc,hc']
    omega
  let c (z : ℤ) : ℤ := if z = 0 then t else (p z.natAbs : ℤ) + z.natAbs
  let edge (z : ℤ) := (c z + z, c z - z)
  let G := E.image edge
  have hdiff (z : ℤ) : (edge z).1 - (edge z).2 = 2*z := by dsimp [edge]; omega
  have hg : (differences G).card = 2*n+1 := by
    unfold differences G
    rw [image_image,card_image_of_injective,he,hD]
    intro a b hab
    change (edge a).1 - (edge a).2 = (edge b).1 - (edge b).2 at hab
    rw [hdiff,hdiff] at hab
    omega
  let U := T.image (fun a : ℕ => (a : ℤ))
  let W := T.image (fun a : ℕ => 2*(a : ℤ))
  have hmem (z : ℤ) (hz : z ∈ E) :
      (edge z).1 ∈ U ∧ (edge z).2 ∈ U ∧ (edge z).1 + (edge z).2 ∈ W := by
    rcases mem_insert.mp hz with rfl | hz
    · simp only [edge,c,↓reduceIte,add_zero,sub_zero]
      exact ⟨mem_image.mpr ⟨t,ht,rfl⟩,mem_image.mpr ⟨t,ht,rfl⟩,mem_image.mpr ⟨t,ht,by omega⟩⟩
    rcases mem_union.mp hz with h | h
    · have ne := (hP z h).ne'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨_,h1,h2,h3⟩ := hp a ha
      simp only [edge,c,ne,↓reduceIte,Int.natAbs_natCast]
      exact ⟨mem_image.mpr ⟨_,h3,by omega⟩,mem_image.mpr ⟨_,h1,by omega⟩,
        mem_image.mpr ⟨_,h2,by omega⟩⟩
    · have ne := (hQ z h).ne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨_,h1,h2,h3⟩ := hp a ha
      simp only [edge,c,ne,↓reduceIte,Int.natAbs_neg,Int.natAbs_natCast]
      exact ⟨mem_image.mpr ⟨_,h1,by omega⟩,mem_image.mpr ⟨_,h3,by omega⟩,
        mem_image.mpr ⟨_,h2,by omega⟩⟩
  rw [← hT]
  refine ⟨G,hg,?_,?_,?_⟩
  · refine (card_le_card (t := U) ?_).trans card_image_le
    intro x hx
    obtain ⟨_,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
    exact (hmem z hz).1
  · refine (card_le_card (t := U) ?_).trans card_image_le
    intro x hx
    obtain ⟨_,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
    exact (hmem z hz).2.1
  · refine (card_le_card (t := W) ?_).trans card_image_le
    intro x hx
    obtain ⟨_,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp'
    exact (hmem z hz).2.2

/-- The signed encoding from SignedMatching applied at the optimal exponent. -/
private theorem signed_kit_ratio {n : ℕ} (hn : 0 < n) :
    kitExponent ≤ log (K n) / log ((2*n+1 : ℕ) : ℝ) := by
  obtain ⟨G,hG,hx,hy,hs⟩ := signed_kit_projections hn
  rw [← hG]
  exact optimal_projection G (K n) (by omega) hx hy hs

theorem strict_full_ratio {m : ℕ} (hm : 2 ≤ m) :
    kitExponent < log m / log ((2*m-1 : ℕ) : ℝ) := by
  have h : (2*m-1)^3 ≤ m^5 := by
    by_cases h3 : 3 ≤ m
    · calc
        _ ≤ (2*m)^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = 2^3*m^3 := mul_pow _ _ _
        _ ≤ m^2*m^3 := Nat.mul_le_mul_right _ ((by decide : 2^3 ≤ 3^2).trans
          (Nat.pow_le_pow_left h3 2))
        _ = m^5 := by ring
    · rw [show m = 2 by omega]
      decide
  have hp : 1 < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*m-1 by omega)
  have he : ((2*m-1 : ℕ) : ℝ)^3 ≤ (m : ℝ)^5 := by exact_mod_cast h
  have hu := log_le_log (by positivity) he
  rw [log_pow,log_pow] at hu
  norm_num at hu
  apply lt_of_lt_of_le f3_growth.2.2.2
  apply (le_div_iff₀ (log_pos hp)).mpr
  linarith

/-- Equivalently, (2m−1)^α ≤ f₃(m) at the exact limiting exponent α. -/
theorem signed_matching_ratio {m : ℕ} (hm : 2 ≤ m) :
    kitExponent ≤ log (f3 m) / log ((2*m-1 : ℕ) : ℝ) := by
  have hp : 1 < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*m-1 by omega)
  have h : 0 < m-1 := by omega
  have hK := signed_kit_ratio h
  rw [show 2*(m-1)+1 = 2*m-1 by omega] at hK
  rcases le_total m (K (m-1)) with hle | hle
  · have hm' := kit_pred_le_f3 m
    rw [min_eq_left hle] at hm'
    exact (strict_full_ratio hm).le.trans (div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hm'))
      (log_pos hp).le)
  · have hm' := kit_pred_le_f3 m
    rw [min_eq_right hle] at hm'
    exact hK.trans (div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast K_pos h) (by exact_mod_cast hm')) (log_pos hp).le)

/-- Testing every matching size is equivalent to testing all signed finite
projection sets, with the same exponent and constant one in both directions. -/
theorem projection_iff_signed_matching (x : ℝ) :
    ProjectionBound x ↔
      ∀ m : ℕ, 2 ≤ m → x ≤ log (f3 m) / log ((2*m-1 : ℕ) : ℝ) := by
  rw [projection_iff]
  constructor
  · intro hx m hm
    exact hx.trans (signed_matching_ratio hm)
  intro hx
  apply ge_of_tendsto f3_log_limit
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hpos : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hle : (m : ℝ) ≤ ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*m-1 by omega)
  have hlog := log_le_log (by positivity) hle
  have hf : 1 ≤ f3 m := by
    have := K_pos (show 0 < m-1 by omega)
    have := kit_pred_le_f3 m
    omega
  exact (hx m hm).trans (div_le_div_of_nonneg_left
    (log_nonneg (by exact_mod_cast hf)) (log_pos hpos) hlog)

end Erdos650Three

#print axioms Erdos650Three.signed_matching_ratio
#print axioms Erdos650Three.projection_iff_signed_matching
