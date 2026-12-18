# Next mirror batch (Dec 18)

**Generated, not certified:** `P15_3_9_0` emitted a tree with no reported survivor: 125,649 nodes, 578 vertices, 3,329 family records after splitting. The generated JSON hashes to `e705cc5f2235252f08b811e873ae33c7e59a15ee58b6da003442bc1599b4f9fc`. Its mirror would establish `P15_6_12_0`; both remain out of the Lean ledger until a full replay and mirror conclusion pass.

Generate on the #120 base `5be9e494adaa4056cde1917cbc2d7c04c82c5d22` or the fixed stack below:
```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 F3_FREEZE_COLOUR=1 \
  python3 research/f3-kernel-trees/gen.py 15 3 9 0 work/p_15_3_9_0.json
```

Pinned Lean 4.33.1 / Mathlib 0df444a checker core built warning-fatal; all 27 printed declarations used only standard axioms. Use #118 table shards and this branch’s family splitter, then build the exact All and `refuteLooseMirror` conclusions. Run the standard axiom checker on both.

**Repaired generator wall:** the old generator aborts on a real equal-step leaf for `P15_4_10_0`; the old build of `P15_3_10_0` reproduced the same exception. [Draft #121](https://github.com/Svyable/erdos-650/pull/121), exact-recovery patch `1375f228d90156def65c3cc250c08e528d607982`, adds rational elimination only when the quick numerical guess cannot be checked. It exactly recovered the first real failing leaf, and `python3 -O research/f3-kernel-trees/check-gap.py` passed 2,052 checks at `3f294158a6c1eb4943896b130447fd9c56b6b06a`. This changes the generator only, never what Lean accepts.

Replays are local and still running at this checkpoint. Keep `P15_4_9_0` active and route each finished tree straight to replay. Do not increment the closure count for a generated artifact, a table-only pass, or a mirrored strict profile.
