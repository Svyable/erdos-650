import RankClosure
import RankDecision

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Twelve.BalancedRank

/-- No genuine regular thirteen-label window has three strips of four points each. -/
theorem balanced_thirteen_window {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0 < N) (hS : S.card = 13)
    (hreg : ∀ a ∈ S, a < N ∨ ¬ N ∣ k)
    (hL : (Lcut G k N).card = 4) (hM : (Mcut G k N).card = 4)
    (hR : (Rcut G k N).card = 4) : False :=
  balanced_false_of_search_false search_false (actual_geometry h hN hreg) hL hM hR
    ((cut_card h hN hreg _ (Or.inl rfl)).trans hS)
    ((cut_card h hN hreg _ (Or.inr rfl)).trans hS)

#print axioms balanced_thirteen_window
end Erdos650Twelve.BalancedRank
