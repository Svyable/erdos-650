import Core354

/-! Kernel decide chunk checks (file 2 of 8; compiled in parallel in CI). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

theorem check_layer4_chunk2 : checkLayer 7 layer4_2 layer5 = true := by decide
theorem check_layer4_chunk10 : checkLayer 7 layer4_10 layer5 = true := by decide
theorem check_layer3_chunk6 : checkLayer 6 layer3_6 layer4 = true := by decide
theorem check_layer3_chunk14 : checkLayer 6 layer3_14 layer4 = true := by decide
theorem check_layer1_chunk0 : checkLayer 4 layer1 layer2 = true := by decide

end Erdos650Twelve.Unbalanced354
