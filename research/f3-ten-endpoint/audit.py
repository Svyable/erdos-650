"""Require all named proof audits, including transitive axiom restrictions."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
groups = {
    "ten.audit.log": ("Erdos650TenEndpoint", [
        "selected_pair_capacity", "sum_cost", "good_model", "good_count_le_six",
        "exceptional_anchors", "exceptional_good_count_le_four", "neighborhood_ge",
        "matching_of_card_le_ten", "f3_eq_of_le_ten", "f3_ten"]),
    "endpoint.audit.log": ("Erdos650Endpoint", [
        "strict_thirds", "seven_points_four_triples",
        "exceptional_boundary_control", "four_triples_control"]),
    "distinct-gap.audit.log": ("Erdos650", ["distinct_gap_nine_points"]),
    "nine.audit.log": ("Erdos650Three", ["f3_le", "f3_nine"]),
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
count = 0
for filename, (namespace, names) in groups.items():
    log = (root / filename).read_text()
    for name in names:
        key = "'" + namespace + "." + name + "'"
        match = re.search(re.escape(key) + r" depends on axioms: \[([^\]]*)\]", log)
        if match:
            axioms = {x.strip() for x in match[1].split(",") if x.strip()}
        elif key + " does not depend on any axioms" in log:
            axioms = set()
        else:
            raise SystemExit("Missing audit: " + key)
        if not axioms <= allowed:
            raise SystemExit("Forbidden axioms: " + key + " " + repr(axioms))
        print(key, sorted(axioms))
        count += 1
print(f"PASS: {count} named declarations; standard axioms only")
