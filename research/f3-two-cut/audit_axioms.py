import re
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
empty = re.findall(r"'([^']+)' does not depend on any axioms", text)
names = {name for name, _ in rows} | set(empty)
expected = {
    "Erdos650Ten.two_cut_capacity", "Erdos650Ten.integer_neighborhood_square",
    "Erdos650Ten.unique_deficiency", "Erdos650Ten.saturated_impossible",
    "Erdos650Ten.closure_falsifier", "Erdos650Ten.pooled_count_falsifier",
    "Erdos650Ten.capacity_boundary", "Erdos650Ten.saturated_window_impossible",
    "Erdos650Ten.integer_matching", "Erdos650Ten.matching_of_card_le_ten",
    "Erdos650Ten.fScale_three_small", "Erdos650Ten.fScale_three_ten",
    "Erdos650Three.good_iff_matching", "Erdos650Three.f3_eq_fScale",
    "Erdos650Three.f3_eq_le_ten", "Erdos650Three.f3_ten",
}
if names != expected or len(rows) + len(empty) != len(expected):
    raise SystemExit(f"Missing, duplicate, or unexpected audit declarations: {names}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in rows:
    used = {part.strip() for part in raw.split(",") if part.strip()}
    if not used <= allowed:
        raise SystemExit(f"Forbidden transitive axiom for {name}: {used - allowed}")
print(f"PASS: {len(expected)} named transitive axiom audits; standard allowlist only")
