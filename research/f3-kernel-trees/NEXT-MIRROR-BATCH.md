# Next mirror batch (Dec 18)

**Generated, not certified:** `P15_3_9_0` emitted a tree with no reported survivor: 125,649 nodes, 578 vertices, 14,976 family records and 3,329 root tokens after splitting. The generated JSON hashes to `e705cc5f2235252f08b811e873ae33c7e59a15ee58b6da003442bc1599b4f9fc`. Its mirror would establish `P15_6_12_0`; both remain out of the Lean ledger until a full replay and mirror conclusion pass.

Generate on the #120 base `5be9e494adaa4056cde1917cbc2d7c04c82c5d22` or the fixed stack below:
```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 F3_FREEZE_COLOUR=1 \
  python3 research/f3-kernel-trees/gen.py 15 3 9 0 work/p_15_3_9_0.json
```

Pinned Lean 4.33.1 / Mathlib 0df444a checker core built warning-fatal; all 27 printed declarations used only standard axioms. Use #118 table shards and this branch’s family splitter, then build the exact All and `refuteLooseMirror` conclusions. Run the standard axiom checker on both.

**Repaired generator wall:** the old generator aborts on a real equal-step leaf for `P15_4_10_0`; the old build of `P15_3_10_0` reproduced the same exception. [Draft #121](https://github.com/Svyable/erdos-650/pull/121), exact-recovery patch `1375f228d90156def65c3cc250c08e528d607982`, adds rational elimination only when the quick numerical guess cannot be checked. It exactly recovered the first real failing leaf, and `python3 -O research/f3-kernel-trees/check-gap.py` passed 2,052 checks at `3f294158a6c1eb4943896b130447fd9c56b6b06a`. This changes the generator only, never what Lean accepts.

Replays are local and still running at this checkpoint. Keep `P15_4_9_0` active and route each finished tree straight to replay. Do not increment the closure count for a generated artifact, a table-only pass, or a mirrored strict profile.

## Focused replay update

The single giant numeral for the packed family table was the load bottleneck. In draft #121, `35475f1f77356f57368599ec8e0dc0b8b656672a` emits a balanced tree of exact hexadecimal chunks with `Nat.shiftLeft` and addition for masks over one million bits. On the real `P15_3_9_0` table, `FamilyData.lean` compiled in 8.94 s. After applying #119's family splitter (128 rows), the first shard passed, and flipping the lowest bit of `F` caused Lean to reject the first shard. No checker predicate changed. Use both fixes in subsequent rebuilds; whole-profile verification is still in progress. The second generated tree, `P15_4_9_0`, has 228,129 nodes and 11,139 family records; all its adjacency table pieces checked but it also hit the large numeral load. Prioritize completing the first profile and its mirror before scaling search.

The focused `P15_3_9_0` replay has now passed all 117 family shards, reassembled `Base` (10 s), and passed `Subs` (2 s). The first three Q modules passed in 11–14 s each, with three concurrent Lean jobs. Remaining tree modules, `All`, and the separate mirror conclusion still have to compile before incrementing the ledger.

## Critical-path topology

```text
vertex/adjacency shards + 117 family shards
  -> Base -> Subs -> { Root | Q0 ... Q145 } -> All.closed
PacketMirror (checked separately) --------------------+-> MirrorReceipt.closed
```

All 146 Q modules import only `Subs`; none imports another Q. The root also imports only `Subs`, so it was pulled forward and passed warning-fatal Lean in 3 seconds. `PacketMirror` passed separately in 9 seconds with standard axioms. Neither result closes the profile in isolation. At this checkpoint 36/146 Q modules have compiled, with a memory-guarded fourth worker checking the far end of the queue so the original three workers can reuse those results. `All` imports the root and all 146 Q modules, then the mirror receipt imports `All` and `PacketMirror`. Audit both endpoint declarations before counting either profile. Do not split the final join by omitting Q imports.
