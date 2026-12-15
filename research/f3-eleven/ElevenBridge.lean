module

public import ElevenHall
public import CanonicalBridge

set_option warningAsError true
set_option autoImplicit false
@[expose] public section

namespace Erdos650Three

/-- The existing three-window definition, with all quantifiers retained. -/
theorem f3_eq_le_eleven (m : ℕ) (hm : m ≤ 11) : f3 m = m := by
  rw [f3_eq_fScale]
  exact Erdos650Eleven.fScale_three_small m hm

theorem f3_eleven : f3 11 = 11 := f3_eq_le_eleven 11 (by decide)

#print axioms f3_eq_le_eleven
#print axioms f3_eleven
end Erdos650Three
