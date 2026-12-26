import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem root_22 : rootCheck 22 = false := by decide +kernel
#print axioms root_22

set_option maxHeartbeats 4000000 in
theorem second_15_4 : ∀ j : Fin 148, secondCheck 15 (j.val+61) = false := by decide +kernel
#print axioms second_15_4

end F3Book.Sharp456
