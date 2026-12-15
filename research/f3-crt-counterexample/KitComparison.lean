import KitSmall
import KitSubadd
import KitLowerApex
import SignedMatching

namespace Erdos650Three

/-- Exact open-window matching is controlled in both directions by the minimum
cardinality of a three-term progression kit with m distinct positive gaps. -/
theorem kit_comparison (m : ℕ) :
    K m - 3 ≤ f3 m ∧ f3 m ≤ 3*K m := by
  refine ⟨?_, f3_le_three_K m⟩
  refine Erdos650Projection.f3_lower_of_kit_cost K ?_ K_subadd 2
    (K_add_two_of_subadd K_subadd) m
  intro D A p hp
  exact K_le_of_kit ⟨D,p,rfl,hp⟩

#print axioms kit_comparison
#print axioms Lower.KT.sumDifferenceBound
#print axioms signed_progression_bound
#print axioms good_signedRank
#print axioms f3_signed_power
end Erdos650Three
