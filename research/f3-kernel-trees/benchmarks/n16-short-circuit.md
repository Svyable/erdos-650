# 16-label short-circuit experiment

Generator-only switches: `F3_COLOUR_FIRST=1` runs the existing verified
colour-leaf test before building rows and calling the LP solver.
`F3_PROJECT_GAPS=1` computes an exact rational quotient by the homogeneous row
equalities. One normal form per selected step replaces a rank test per pair.
A collision reconstructs and checks the existing integer equal-step witness
before exporting it. No new Lean leaf format or trusted assumptions.

Controls used frozen colour order, exact core and primal reuse, one BLAS thread,
Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 for replay.

| Profile | Nodes, before/after | Primal LP calls, before/after |
| --- | ---: | ---: |
| P15_2_11_0 | 2101 / 2101 | 690 / 302 |
| P15_4_8_0 | 703 / 703 | 284 / 260 |

These are reductions in solver calls, not tree-size reductions. Exact projection
and numeric gap discovery produced the same node and LP counts on these
controls; no general speed claim or full-rank closure is made. The default
search order stays unchanged. For sparse live sets, iteration uses the same
colour order without scanning all vertices; the two test certificates were
unchanged byte-for-byte by that change.

`python3 -I -O check-gap.py` passed 2,052 span controls and 2,048 shadow
controls including independent-coordinate mutations. An equality witness is
still reconstructed from the packet rows; numerical feasibility never
discharges a leaf.

`replay/pending/p_15_2_11_0.json.gz` holds the 2,101-node output (raw SHA-256
`6e3c94076ac3a46a82364e37ab8ad61b7c91934445013b6e5956a804b9cd5573`).
It is not a checked profile until its `.closed` theorem and axiom audit pass.

