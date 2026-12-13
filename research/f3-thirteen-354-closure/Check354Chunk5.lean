import Core354

/-! Kernel decide chunk checks (file 5 of 8; compiled in parallel in CI). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

theorem check_layer4_chunk5 : checkLayer 7 layer4_5 layer5 = true := by decide
theorem check_layer3_chunk1 : checkLayer 6 layer3_1 layer4 = true := by decide
theorem check_layer3_chunk9 : checkLayer 6 layer3_9 layer4 = true := by decide
theorem check_layer2_chunk2 : checkLayer 5 layer2_2 layer3 = true := by decide

end Erdos650Twelve.Unbalanced354
