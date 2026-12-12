#!/usr/bin/env python3
"""Reject admissions, unexpected output, missing targets and extra proof axioms."""
import re
import sys
from pathlib import Path
EXPECTED = set([
  "Erdos650.rectangle_impossible",
  "Erdos650.affine_rectangle_impossible",
  "Erdos650.eight_points_five_triples",
  "Erdos650.selected_pair_capacity",
  "Erdos650.good_triples",
  "Erdos650.neighborhood_ge",
  "Erdos650.matching_of_card_le_nine",
  "Erdos650.nine_matching",
  "Erdos650.f3_eq_of_le_nine",
  "Erdos650.f3_nine",
  "Erdos650.F3Ten.potential_short_index",
  "Erdos650.F3Ten.two_gap_forbidden",
  "Erdos650.F3Ten.potential_index",
  "Erdos650.F3Ten.three_gap_forbidden",
  "Erdos650.F3Ten.four_gap_forbidden",
  "Erdos650.F3Ten.five_gap_forbidden",
  "Erdos650.F3Ten.beyond_twoN_forbidden",
  "Erdos650.F3Ten.two_nonzero_mod_three",
  "Erdos650.F3Ten.one_nonzero_mod_two",
  "Erdos650.F3Ten.one_nonzero_mod_five",
  "Erdos650.F3Ten.one_nonzero_mod_three",
  "Erdos650.F3Ten.six_window",
  "Erdos650.F3Ten.seven_window",
  "Erdos650.F3Ten.half_window",
  "Erdos650.F3Ten.slot_potential",
  "Erdos650.F3Ten.four_missing_small",
  "Erdos650.F3Ten.missing_half",
  "Erdos650.F3Ten.selectedPairs_card",
  "Erdos650.F3Ten.selectedPairs_valid",
  "Erdos650.F3Ten.ordered_pair_budget",
  "Erdos650.F3Ten.selected_pair_capacity_with_missing",
  "Erdos650.F3Ten.three_short_pairs",
  "Erdos650.F3Ten.good_triples_nine",
  "Erdos650.F3Ten.pair_capacity_defect_of_small",
  "Erdos650.F3Ten.quadratic_neighbor_bound_of_small",
  "Erdos650.F3Ten.ten_neighborhood_impossible",
  "Erdos650.F3Ten.neighborhood_ge_ten",
  "Erdos650.matching_of_card_le_ten",
  "Erdos650.ten_matching",
  "Erdos650.f3_eq_of_le_ten",
  "Erdos650.f3_ten",
  "Erdos650.ten_budget_endpoint_forced",
  "Erdos650.distinct_gap_nine_points",
  "Erdos650.ten_no_endpoint_budget_impossible",
  "Erdos650.full_row_two_hits",
  "Erdos650.distinct_gap_three_by_three"
])
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
def main():
    for path in map(Path, sys.argv[2:]):
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", path.read_text()):
            raise SystemExit(f"Forbidden proof token in {path}")
    seen = set()
    for line in Path(sys.argv[1]).read_text().splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        empty = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if empty:
            name, axioms = empty[1], set()
        elif m:
            name, axioms = m[1], set(filter(None, m[2].split(", ")))
        else:
            raise SystemExit(f"Unexpected compiler output: {line}")
        if axioms - ALLOWED:
            raise SystemExit(f"Disallowed axioms for {name}: {axioms-ALLOWED}")
        if name in seen:
            raise SystemExit(f"Duplicate audit entry: {name}")
        seen.add(name)
    if seen != EXPECTED:
        raise SystemExit(f"Audit mismatch: missing={EXPECTED-seen}, extra={seen-EXPECTED}")
    print(f"PASS: {len(seen)} named declarations; no admissions; standard axioms only")
if __name__ == "__main__":
    main()
