import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem second_16_0 : ∀ j : Fin 14, secondCheck 16 (j.val+17) = false := by decide +kernel
#print axioms second_16_0

set_option maxHeartbeats 4000000 in
theorem root_29 : rootCheck 29 = false := by decide +kernel
#print axioms root_29

set_option maxHeartbeats 4000000 in
theorem root_38 : rootCheck 38 = false := by decide +kernel
#print axioms root_38

set_option maxHeartbeats 4000000 in
theorem root_64 : rootCheck 64 = false := by decide +kernel
#print axioms root_64

set_option maxHeartbeats 4000000 in
theorem root_79 : rootCheck 79 = false := by decide +kernel
#print axioms root_79

set_option maxHeartbeats 4000000 in
theorem root_91 : rootCheck 91 = false := by decide +kernel
#print axioms root_91

end F3Book.Sharp456
