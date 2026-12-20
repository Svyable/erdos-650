import FirstFailureSkeleton
import RankedRank15

/-! The final open-3N statement. Compiles only once `RankedRank15.olean`
(the complete 15-mark ranked dispatcher, every donor imported) is on the
same pinned Lean path as `Closure.olean`. -/

set_option autoImplicit false

namespace KernelClosure
open Erdos650Three

theorem first_failure : IsLeast {m : ℕ | f3 m < m} 17 :=
  first_failure_of_rank15 KernelRankedRank15.closes_rank

end KernelClosure

#print axioms KernelClosure.first_failure
