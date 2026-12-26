import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem second_15_3 : ∀ j : Fin 17, secondCheck 15 (j.val+44) = false := by decide +kernel
#print axioms second_15_3

set_option maxHeartbeats 4000000 in
theorem root_23 : rootCheck 23 = false := by decide +kernel
#print axioms root_23

set_option maxHeartbeats 4000000 in
theorem root_48 : rootCheck 48 = false := by decide +kernel
#print axioms root_48

set_option maxHeartbeats 4000000 in
theorem root_80 : rootCheck 80 = false := by decide +kernel
#print axioms root_80

end F3Book.Sharp456
