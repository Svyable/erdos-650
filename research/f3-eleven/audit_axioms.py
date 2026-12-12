"""Fail closed on missing, duplicate or nonstandard theorem axiom reports."""
import re, sys
from pathlib import Path
NAMES = set(["Erdos650Ten.unique_deficiency","Erdos650Ten.saturated_impossible","Erdos650Ten.closure_falsifier","Erdos650Ten.pooled_count_falsifier","Erdos650Ten.capacity_boundary","Erdos650Ten.saturated_window_impossible","Erdos650Ten.integer_matching","Erdos650Ten.matching_of_card_le_ten","Erdos650Ten.fScale_three_small","Erdos650Ten.fScale_three_ten","Erdos650Three.good_iff_matching","Erdos650Three.f3_eq_fScale","Erdos650Three.f3_eq_le_ten","Erdos650Three.f3_ten","Erdos650Eleven.midpoint_capacity","Erdos650Eleven.cut_capacity","Erdos650Eleven.deficiency_profiles","Erdos650Eleven.regular_deficiency_impossible","Erdos650Eleven.separate_capacity_falsifier","Erdos650Eleven.strict_endpoint_control","Erdos650Eleven.boundary_capacity","Erdos650Eleven.ten_card_le_window","Erdos650Eleven.eleven_window_card","Erdos650Eleven.integer_matching","Erdos650Eleven.matching_of_card_le_eleven","Erdos650Eleven.fScale_three_small","Erdos650Eleven.fScale_three_eleven","Erdos650Three.f3_eq_le_eleven","Erdos650Three.f3_eleven"])
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PATTERN = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
def check(text):
    found = []
    for m in PATTERN.finditer(text):
        name, ax = m.groups()
        actual = {x.strip() for x in (ax or "").split(",") if x.strip()}
        if not actual <= ALLOWED:
            raise ValueError(("nonstandard axioms", name, actual))
        if name in NAMES:
            found.append(name)
    if len(found) != len(NAMES) or set(found) != NAMES:
        raise ValueError(("missing/duplicate reports", NAMES-set(found), found))
if __name__ == "__main__":
    text = Path(sys.argv[1]).read_text()
    check(text)
    for mutation in [
        text.replace(next(iter(NAMES)), "MISSING_NAME"),
        text+"\n'Erdos650Three.f3_eleven' depends on axioms: [sorryAx]\n",
        text+"\n'Erdos650Three.f3_eleven' depends on axioms: [customAxiom]\n",
        text+"\n'Erdos650Three.f3_eleven' does not depend on any axioms\n",
    ]:
        try:
            check(mutation)
        except ValueError:
            pass
        else:
            raise SystemExit("negative axiom-audit control accepted")
    print("29 exact named reports; standard axioms only; 4 negative audit controls PASS")
