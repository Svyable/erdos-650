import Core354

/-! Kernel decide chunk checks (file 4 of 8; compiled in parallel in CI). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

theorem check_layer4_chunk4 : checkLayer 7 layer4_4 layer5 = true := by decide
theorem check_layer3_chunk0 : checkLayer 6 layer3_0 layer4 = true := by decide
theorem check_layer3_chunk8 : checkLayer 6 layer3_8 layer4 = true := by decide
theorem check_layer2_chunk1 : checkLayer 5 layer2_1 layer3 = true := by decide

end Erdos650Twelve.Unbalanced354
