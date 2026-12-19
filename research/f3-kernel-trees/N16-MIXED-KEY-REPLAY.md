# 16-label strict slice P15_6_10_1

A complete certificate for this profile, not a closure of the full 16-label rung. The 15-mark profile's target is 15 blocks (strict frame), on the open-3N reduction for 16 labels. Lean proved `P15_6_10_1.closed` from the unchanged checker at e68b983. It checked the whole table, all family shards, all Q modules, Root and All. The standard-axiom audit passed: 8 required declarations, 32 audited. Lean 4.33.1 / Mathlib 0df444a. No extra checker assumptions.

350 vertices, 2,523 tree nodes, 91 mixed-key colour leaves. Without the mixed-key cut this generated 2,537 nodes; the cut is not a significant performance win on this slice. SHA-256 of the decompressed certificate: `1c525acd1876c300893276e8baa510a983f7d57c7b611815434af0e03ed8e44c`.

```sh
mkdir -p work
gzip -dc research/f3-kernel-trees/samples/n15-mixed-key/p_15_6_10_1.json.gz > work/p_15_6_10_1.json
TABLE_ROWS=24 F3_JOBS=2 CH=600 G=1 bash research/f3-kernel-trees/check.sh work/p_15_6_10_1.json
```

To regenerate, run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 F3_FREEZE_COLOUR=1 F3_KEY_COVER=1 python3 research/f3-kernel-trees/gen.py 15 6 10 1 work/p_15_6_10_1.json`. Next: check the strict `P15_4_9_1` and loose `P15_5_9_0` trees, and only count the latter's mirror after the separate theorem checks. Neither this receipt nor any aggregate profile count replaces the complete Lean coverage theorem.
