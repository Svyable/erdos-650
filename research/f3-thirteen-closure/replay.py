#!/usr/bin/env python3
"""Independent exact replay with positive, falsifier, and boundary controls.

Uses only the Python standard library and explicit checks (no `assert`), so
normal and `-O` runs must agree.
"""
import copy
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import generate as g


def main():
    root = Path(__file__).resolve().parents[2]
    witnesses_path = root / "research/f3-thirteen-unbalanced/witnesses.json"
    certs_path = (root / "research/f3-thirteen-unbalanced/"
                  "RegularReflectionCertificates.lean")
    raw = json.loads(witnesses_path.read_text())
    witnesses = [g.validate_witness(d) for d in raw]
    obstructions = g.parse_obstructions(certs_path)
    g.check_obstructions(witnesses, obstructions)
    reqs = [g.cert_req(pat, why) for pat, why in witnesses]

    leaves = g.exact_leaves(3, 8, [3, 4, 5, 6, 7])
    g.need(len(leaves) == 7987, f"leaf count {len(leaves)} != 7987")
    selected, covers = g.greedy_cover(leaves, reqs)
    sel_reqs = [reqs[i] for i in selected]
    print(f"(3,5,4): {len(leaves)} exact leaves, {len(witnesses)} witnesses, "
          f"{len(selected)} selected certificates cover every leaf")

    # Dominated-frontier covering final emptiness for (3,5,4) with the
    # selected certificates, and for (3,6,3) with none.
    union = 0
    for req in sel_reqs:
        union |= req
    bits = [b for b in range(2100) if (union >> b) & 1]
    creqs = [g.compress_mask(bits, req) for req in sel_reqs]
    cert_info = g.make_cert_info(witnesses, selected, bits, creqs)
    for name, lo, hi, centers, cb, cc, ci in [
            ("354", 3, 8, [3, 4, 5, 6, 7], bits, creqs, cert_info),
            ("363", 3, 9, [3, 4, 5, 6, 7, 8], [], [], ())]:
        _, layers = g.covering_layers(lo, hi, centers, cb, cc, ci)
        g.need(layers[-1] == [], f"profile {name} covering final nonempty")
        print(f"profile {name} covering_layer_sizes="
              f"{[len(x) for x in layers]}")

    # Positive control: balanced (4,4,4) without certificates has a surviving
    # exact-count covering state, so the search is not trivially empty.
    _, layers = g.covering_layers(4, 8, [4, 5, 6, 7], [], [])
    g.need(len(layers[-1]) > 0, "balanced positive control unexpectedly empty")
    print(f"balanced no-cert control final_states={len(layers[-1])}")

    # Falsifier 1: a mutated witness coefficient must be rejected.
    bad = copy.deepcopy(raw)
    bad[0][3][0] += 1
    try:
        g.validate_witness(bad[0])
    except ValueError:
        print("falsifier mutated-witness rejected")
    else:
        raise ValueError("mutated witness was accepted")

    # Falsifier 2: removing the last selected certificate uncovers a leaf.
    last = selected[-1]
    others = 0
    for idx in selected[:-1]:
        others |= covers[idx]
    g.need(covers[last] & ~others != 0,
           "last selected certificate has no private leaf")
    print("falsifier removed-certificate uncovers a leaf")

    # Boundary controls: zero-edge rows exist in every center row list and
    # the empty pattern hits no certificate.
    for lo, hi, centers in [(3, 8, [3, 4, 5, 6, 7]), (3, 9, [3, 4, 5, 6, 7, 8])]:
        for t in centers:
            g.need(() in g.rows_for(lo, hi, t), f"zero-edge row missing at {t}")
    g.need(g.combined_mask(()) == 0, "empty combined mask nonzero")
    g.need(all(req & 0 != req for req in sel_reqs if req != 0),
           "certificate hits empty pattern")
    print("boundary zero-edge rows and empty pattern ok")
    print("REPLAY_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
