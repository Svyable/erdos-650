import Threshold
import FinalGadgets
import Mathlib.Algebra.Order.Floor.Ring

namespace PacketRanks
open Erdos650Three

/-- Complete threshold implication against the canonical seventeen-label witness. -/
theorem assembled_first_failure (h : Coverage) : IsLeast {m : ℕ | f3 m < m} 17 :=
  first_failure_of_coverage h f3_seventeen_lt

end PacketRanks

#print axioms PacketRanks.assembled_first_failure
