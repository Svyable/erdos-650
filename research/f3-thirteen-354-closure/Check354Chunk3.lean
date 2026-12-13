import Core354

/-! Kernel decide chunk checks (file 3 of 8; compiled in parallel in CI). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

theorem check_layer4_chunk3 : checkLayer 7 layer4_3 layer5 = true := by decide
theorem check_layer4_chunk11 : checkLayer 7 layer4_11 layer5 = true := by decide
theorem check_layer3_chunk7 : checkLayer 6 layer3_7 layer4 = true := by decide
theorem check_layer2_chunk0 : checkLayer 5 layer2_0 layer3 = true := by decide
theorem check_layer0_chunk0 : checkLayer 3 layer0 layer1 = true := by decide

end Erdos650Twelve.Unbalanced354
