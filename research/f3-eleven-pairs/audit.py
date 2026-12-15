#!/usr/bin/env python3
"""Audit exact named new declarations and all printed transitive reports."""
import re, sys
from pathlib import Path
expected = {
  "DistinctGapTen": [
    "Erdos650.ten_point_gap_falsifier",
    "Erdos650.ten_point_seven_control",
    "Erdos650.ten_two_hits_repeat",
    "Erdos650.ten_full_ap_rows_impossible",
    "Erdos650.ten_sumdiff_three_three_four",
    "Erdos650.distinct_gap_ten_points"
  ],
  "MissingPairs": [
    "Erdos650ElevenPairs.legal_step",
    "Erdos650ElevenPairs.gap_two_missing",
    "Erdos650ElevenPairs.gap_three_missing",
    "Erdos650ElevenPairs.gap_four_missing",
    "Erdos650ElevenPairs.gap_five_missing",
    "Erdos650ElevenPairs.baseMissing_periodic",
    "Erdos650ElevenPairs.baseMissing_card",
    "Erdos650ElevenPairs.sixIndices_card",
    "Erdos650ElevenPairs.six_missing_pairs"
  ],
  "ElevenCapacity": [
    "Erdos650ElevenPairs.orderedPairs_card",
    "Erdos650ElevenPairs.selectedPairs_card",
    "Erdos650ElevenPairs.selectedPairs_spec",
    "Erdos650ElevenPairs.five_high_points_impossible",
    "Erdos650ElevenPairs.high_clique_card_le_four",
    "Erdos650ElevenPairs.high_selected_capacity",
    "Erdos650ElevenPairs.selected_pair_capacity_le39"
  ],
  "F3Eleven": [
    "Erdos650ElevenPairs.rectangle_impossible",
    "Erdos650ElevenPairs.affine_rectangle_impossible",
    "Erdos650ElevenPairs.eight_points_five_triples",
    "Erdos650ElevenPairs.eight_points_five_pairs",
    "Erdos650ElevenPairs.good_count_le_seven",
    "Erdos650ElevenPairs.exceptional_good_count_le_five",
    "Erdos650ElevenPairs.neighborhood_ge",
    "Erdos650ElevenPairs.matching_of_card_le_eleven",
    "Erdos650ElevenPairs.f3_eq_of_le_eleven",
    "Erdos650ElevenPairs.f3_eleven"
  ]
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
root = Path(sys.argv[1])
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
total = 0
for module,names in expected.items():
    text = (root/(module+".audit.log")).read_text()
    reports = list(pattern.finditer(text))
    found = []
    for match in reports:
        name, axioms = match.groups()
        actual = {x.strip() for x in (axioms or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("nonstandard reachable axioms",module,name,actual))
        if name in names:
            found.append(name)
    if len(found) != len(names) or set(found) != set(names):
        raise SystemExit(("missing or duplicate named reports",module,found,names))
    total += len(found)
    print(module, "named audits", len(found), "PASS")
for module in ("DistinctGap","F3Nine","Endpoint","F3TenEndpoint"):
    reports = list(pattern.finditer((root/(module+".audit.log")).read_text()))
    if not reports:
        raise SystemExit(("missing parent reports",module))
    for match in reports:
        name,axioms = match.groups()
        actual = {x.strip() for x in (axioms or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("nonstandard parent axioms",module,name,actual))
print("EXACT_NEW_NAMED_AUDITS",total,"STANDARD_ONLY")
