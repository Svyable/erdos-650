#!/usr/bin/env python3
"""Connect generated kernel coverage to the public open-3N matching theorem."""
import os
from pathlib import Path
import sys

nmax = int(os.environ.get("F3_NMAX", "15"))
if not 0 <= nmax <= 15:
    raise SystemExit("F3_NMAX must be in 0..15")
cap = nmax + 1
src = f"""
import SixteenApex
import Coverage

set_option autoImplicit false

namespace KernelApex

theorem model_coverage : PacketSixteen.ModelCoverage {cap} := by
  intro n L H hn
  exact KernelCoverage.kernel_coverage n L H (by omega)

theorem exact {{m : ℕ}} (hm : m ≤ {cap}) : Erdos650Three.f3 m = m :=
  SixteenApex.exact_of_model_coverage (by decide) model_coverage hm
"""
if cap == 16:
    src += """
theorem first_failure : IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17 :=
  SixteenApex.first_failure_of_model_coverage model_coverage

#print axioms KernelApex.first_failure
"""
src += "\n#print axioms KernelApex.exact\nend KernelApex\n"
(Path(sys.argv[1]) / "KernelApex.lean").write_text(src.lstrip())
