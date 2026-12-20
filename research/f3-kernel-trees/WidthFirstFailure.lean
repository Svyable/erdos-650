import FirstFailure
import WidthBands

/-! The sharp threshold is unchanged for all real widths in [3,4). -/
set_option autoImplicit false
namespace KernelClosure
open Erdos650Three

theorem width_first_failure {c : ℝ} (lo : 3 ≤ c) (hi : c < 4) :
    IsLeast {m : ℕ | widthRank c m < m} 17 ∧ widthRank c 17 = 16 :=
  width_transfer_seventeen first_failure lo hi

end KernelClosure
#print axioms KernelClosure.width_first_failure
