import Core354

/-! Kernel decide chunk checks (file 7 of 8; compiled in parallel in CI). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

theorem check_layer4_chunk7 : checkLayer 7 layer4_7 layer5 = true := by decide
theorem check_layer3_chunk3 : checkLayer 6 layer3_3 layer4 = true := by decide
theorem check_layer3_chunk11 : checkLayer 6 layer3_11 layer4 = true := by decide
theorem check_layer2_chunk4 : checkLayer 5 layer2_4 layer3 = true := by decide

end Erdos650Twelve.Unbalanced354
