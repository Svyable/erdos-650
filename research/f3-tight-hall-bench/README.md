# Tight Hall cut on one fixed holdout slice

Benchmark only. No production tree, checker or coverage claim changes here.

Slice: `P14_4_10_0` with `(1,5,6,5,6,10)` selected and all 95 compatible
blocks live (the holdout from `TIGHT-HALL-SHADOW.md`). `gen_bench.py` is
`gen.py` plus three switches: `F3_SLICE` starts the search at that state,
`F3_TIGHT_HALL=1` branches first on a block whose two keys both lie in a
minimum key cover of size exactly the number of additions still needed, and a
`dual_lp` counter. The include child of such a branch then closes by the
existing key-cover or count certificate; no new token is emitted.
`slice_lean.py` cuts the slice tree into pieces exactly as `split.py` does,
appends the slice's own state as the last piece, and the unchanged
`pieceOK` replays every token by `decide +kernel`.

Run `research/f3-tight-hall-bench/bench.sh` (needs numpy, scipy and Lean
v4.33.1; no Mathlib). It reports nodes, branches, primal and dual LP calls,
tokens, generator seconds and Lean replay milliseconds (Subs and piece
modules) separately from the shared vertex-table build, for two generator
settings (`plain`: defaults; `frozen`: `F3_FREEZE_COLOUR=1 F3_KEY_COVER=1`)
with the cut off and on.

## Stacked cuts on 16-label-rung slices (`bench2.sh`)

Profile `P15_4_10_0`, two fixed slices: one block selected and every
compatible block live. `F3_SECOND_HALL=1` adds the second cut: when the key
cover is tight, branch first on a block whose inclusion leaves a key cover
below the remaining need; its include child closes by the existing key-cover
certificate. Configs: `prod` (no flags), `base` (`F3_KEY_COVER=1`), `cut1`
(+ tight double-hit), `cut2` (+ second cut), `both`. Lean time is split into
replay (Subs and pieces), `Base`, and the vertex table.
