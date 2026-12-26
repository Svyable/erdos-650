import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem second_15_0 : ∀ j : Fin 13, secondCheck 15 (j.val+16) = false := by decide +kernel
#print axioms second_15_0

set_option maxHeartbeats 4000000 in
theorem root_39 : rootCheck 39 = false := by decide +kernel
#print axioms root_39

set_option maxHeartbeats 4000000 in
theorem root_62 : rootCheck 62 = false := by decide +kernel
#print axioms root_62

end F3Book.Sharp456
