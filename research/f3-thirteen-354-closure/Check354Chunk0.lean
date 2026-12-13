import Core354

/-! Kernel decide chunk checks (file 0 of 8; compiled in parallel in CI). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Twelve.Unbalanced354

theorem check_layer4_chunk0 : checkLayer 7 layer4_0 layer5 = true := by decide
theorem check_layer4_chunk8 : checkLayer 7 layer4_8 layer5 = true := by decide
theorem check_layer3_chunk4 : checkLayer 6 layer3_4 layer4 = true := by decide
theorem check_layer3_chunk12 : checkLayer 6 layer3_12 layer4 = true := by decide
theorem check_layer2_chunk5 : checkLayer 5 layer2_5 layer3 = true := by decide

end Erdos650Twelve.Unbalanced354
