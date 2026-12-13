import Core354

/-! Kernel decide chunk checks (file 1 of 8; compiled in parallel in CI). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

theorem check_layer4_chunk1 : checkLayer 7 layer4_1 layer5 = true := by decide
theorem check_layer4_chunk9 : checkLayer 7 layer4_9 layer5 = true := by decide
theorem check_layer3_chunk5 : checkLayer 6 layer3_5 layer4 = true := by decide
theorem check_layer3_chunk13 : checkLayer 6 layer3_13 layer4 = true := by decide
theorem check_layer2_chunk6 : checkLayer 5 layer2_6 layer3 = true := by decide

end Erdos650Twelve.Unbalanced354
