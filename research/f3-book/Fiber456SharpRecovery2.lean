import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem second_15_2 : ∀ j : Fin 10, secondCheck 15 (j.val+34) = false := by decide +kernel
#print axioms second_15_2

set_option maxHeartbeats 4000000 in
theorem root_5 : rootCheck 5 = false := by decide +kernel
#print axioms root_5

set_option maxHeartbeats 4000000 in
theorem root_55 : rootCheck 55 = false := by decide +kernel
#print axioms root_55

set_option maxHeartbeats 4000000 in
theorem root_63 : rootCheck 63 = false := by decide +kernel
#print axioms root_63

end F3Book.Sharp456
