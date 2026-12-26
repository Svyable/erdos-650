import F3Book.Fiber456SharpSecond
namespace F3Book.Sharp456

set_option maxHeartbeats 4000000 in
theorem root_10 : rootCheck 10 = false := by decide +kernel
#print axioms root_10

set_option maxHeartbeats 4000000 in
theorem root_45 : rootCheck 45 = false := by decide +kernel
#print axioms root_45

set_option maxHeartbeats 4000000 in
theorem root_51 : rootCheck 51 = false := by decide +kernel
#print axioms root_51

set_option maxHeartbeats 4000000 in
theorem root_66 : rootCheck 66 = false := by decide +kernel
#print axioms root_66

end F3Book.Sharp456
