# Mixed-key Hall pruning (opt-in)

The live candidates project to a bipartite graph of first/last keys. Each
key is already an independent class in the packet compatibility graph.
A vertex cover can use both sides. Assign every live candidate to one
cover key, and emit ordinary tag-7 colour classes whenever there are
fewer classes than required picks. Lean still checks every class and
coverage of every live candidate. It does not trust the matching algorithm
or require optimality. Example: edges 00, 01, 02, 10, 20 admit a mixed
cover of size two, whereas both one-sided key counts are three.

* The exact cover oracle matched exhaustive cover enumeration on 69,632
  bipartite graphs (all 3×4 and 4×4 graphs).
* Frozen-colour baseline versus opt-in: P14_3_8_0 1,521 → 1,169 nodes
  (53 mixed-key leaves); P14_4_8_0 1,407 → 1,333 nodes (96 leaves).
* Both reduced 15-label inputs passed sharded Lean at 4.33.1 and Mathlib
  0df444a. Axiom audit: 9 required, 33 audited, only standard axioms.
  This measures node count, not an end-to-end speed guarantee.
* This does not establish a new 16-label profile or global coverage.

Reproduce the controls (first set F3_MATHLIB to the pinned cached Mathlib):
```sh
python3 -O check-key-cover.py
tmp=$(mktemp -d)
F3_FREEZE_COLOUR=1 F3_KEY_COVER=1 python3 -I gen.py 14 3 8 0 "$tmp/p_14_3_8_0.json"
F3_FREEZE_COLOUR=1 F3_KEY_COVER=1 python3 -I gen.py 14 4 8 0 "$tmp/p_14_4_8_0.json"
TABLE_ROWS=24 CH=500 G=2 F3_JOBS=4 bash check.sh "$tmp"/p_*.json
```

The checker and default export are unchanged. The independent-colour
logging pattern also appears in Gocht et al., *Certifying Solvers for
Clique and Maximum Common (Connected) Subgraph Problems*: https://eprints.gla.ac.uk/221064/ .
