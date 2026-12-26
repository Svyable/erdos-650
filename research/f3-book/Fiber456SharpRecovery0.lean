import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem second_15_1 : ∀ j : Fin 5, secondCheck 15 (j.val+29) = false := by decide +kernel
#print axioms second_15_1

set_option maxHeartbeats 4000000 in
theorem root_32 : rootCheck 32 = false := by decide +kernel
#print axioms root_32

set_option maxHeartbeats 4000000 in
theorem root_57 : rootCheck 57 = false := by decide +kernel
#print axioms root_57

set_option maxHeartbeats 4000000 in
theorem root_88 : rootCheck 88 = false := by decide +kernel
#print axioms root_88

set_option maxHeartbeats 4000000 in
theorem root_87 : rootCheck 87 = false := by decide +kernel
#print axioms root_87

end F3Book.Sharp456
