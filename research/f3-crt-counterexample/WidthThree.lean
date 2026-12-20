import FiniteMatchingExponent
import WidthBands

set_option autoImplicit false
namespace Erdos650Three
open Finset Real Filter

theorem width_progression_cover {c : ℝ} (hc : c < 4) (D A : Finset ℕ) (p : ℕ → ℕ)
    (cover : ∀ d ∈ D, p d ∈ A ∧ p d + d ∈ A ∧ p d + 2*d ∈ A) :
    widthRank c D.card ≤ 3 * A.card := by
  have h := width_three_bands hc D A A A p cover
  omega

theorem width_le_three_K {c : ℝ} (hc : c < 4) (m : ℕ) : widthRank c m ≤ 3 * K m := by
  obtain ⟨A,⟨D,p,hD,hcover⟩,hA⟩ := K_hit m
  rw [← hA,← hD]
  exact width_progression_cover hc D A p (fun d hd => (hcover d hd).2)

end Erdos650Three

#print axioms Erdos650Three.widthRank_three
#print axioms Erdos650Three.f3_le_widthRank
#print axioms Erdos650Three.width_progression_cover
#print axioms Erdos650Three.width_le_three_K
