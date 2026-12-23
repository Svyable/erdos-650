import Closure

/-! The open-3N first failure, one import short.

`Closure` supplies ordinary coverage through 13 marks and the checked ranked
14-mark rung (`KernelClosure.ranked_covers`, `KernelClosure.f3_exact` for
`m ≤ 15`). The 17-label counterexample (`f3_seventeen_lt`) and the downward
step (`SixteenApex.good_le`) are already inside `KernelBridge`. The only
missing input is the 15-mark rung, taken here as a hypothesis. It is a
hypothesis, not an axiom: nothing below asserts it. -/

set_option autoImplicit false

namespace KernelClosure
open Erdos650Three

/-- If every 15-mark Hall profile closes (16 labels), the first failure of
the open-3N matching function is exactly 17. -/
theorem first_failure_of_rank15 (top : KernelBridge.RankedClosesRank 15) :
    IsLeast {m : ℕ | f3 m < m} 17 :=
  KernelBridge.first_failure_of_ranked_closes
    (KernelBridge.ranked_covers_succ 14 ranked_covers top)

end KernelClosure

#print axioms KernelClosure.first_failure_of_rank15
