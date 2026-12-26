import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem second_16_2 : ∀ j : Fin 24, secondCheck 16 (j.val+44) = false := by decide +kernel
#print axioms second_16_2

set_option maxHeartbeats 4000000 in
theorem second_16_3 : ∀ j : Fin 141, secondCheck 16 (j.val+68) = false := by decide +kernel
#print axioms second_16_3

end F3Book.Sharp456
