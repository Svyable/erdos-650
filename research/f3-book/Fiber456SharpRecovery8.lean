import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem second_16_1 : ∀ j : Fin 13, secondCheck 16 (j.val+31) = false := by decide +kernel
#print axioms second_16_1

set_option maxHeartbeats 4000000 in
theorem root_30 : rootCheck 30 = false := by decide +kernel
#print axioms root_30

set_option maxHeartbeats 4000000 in
theorem root_60 : rootCheck 60 = false := by decide +kernel
#print axioms root_60

set_option maxHeartbeats 4000000 in
theorem root_86 : rootCheck 86 = false := by decide +kernel
#print axioms root_86

end F3Book.Sharp456
