module

public import TenHall
public import PinnedDefinitions

set_option warningAsError true
set_option autoImplicit false

@[expose] public section

namespace Erdos650Three

theorem good_iff_matching (m r : ℕ) :
    Good m r ↔ ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      Erdos650Ten.HasMatching A x (3 * (N : ℝ)) r := by
  constructor
  · intro h N A hm hA x hx
    exact h N A (fun _ ha => Finset.mem_Icc.mpr (hA _ ha)) hm x hx
  · intro h N A hA hm x hx
    exact h N A hm (fun _ ha => Finset.mem_Icc.mp (hA ha)) x hx

theorem f3_eq_fScale (m : ℕ) : f3 m = Erdos650Ten.fScale 3 m := by
  unfold f3 Erdos650Ten.fScale
  congr 1
  ext r
  exact good_iff_matching m r

theorem f3_eq_le_ten (m : ℕ) (hm : m ≤ 10) : f3 m = m := by
  rw [f3_eq_fScale]
  exact Erdos650Ten.fScale_three_small m hm

theorem f3_ten : f3 10 = 10 := f3_eq_le_ten 10 (by decide)

#print axioms good_iff_matching
#print axioms f3_eq_fScale
#print axioms f3_eq_le_ten
#print axioms f3_ten
end Erdos650Three
