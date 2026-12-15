"""Fail unless every audited theorem depends only on the standard axioms."""
import pathlib
import re
import sys

log = pathlib.Path(sys.argv[1]).read_text()
theorems = [
    "Erdos650Dilation.good_downward",
    "Erdos650Dilation.f3_eq_of_le_of_f3_eq",
    "Erdos650Dilation.f3_eq_of_le_sixteen_of_f3_sixteen",
    "Erdos650Dilation.erdos650_f3_eq_of_le_sixteen_of_f3_sixteen",
    "Erdos650Dilation.fScale_three_eq_of_le_sixteen_of_f3_sixteen",
]
for name in theorems:
    m = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", log)
    if m is None:
        # Lean prints this form when there are no axioms at all.
        if f"'{name}' does not depend on any axioms" in log:
            continue
        raise SystemExit(f"missing axiom audit line for {name}")
    axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if not set(axioms) <= allowed:
        raise SystemExit(f"{name} depends on nonstandard axioms: {axioms}")
if "sorry" in log.lower():
    raise SystemExit("sorry found in audit log")
print("axiom audit passed: standard axioms only")
