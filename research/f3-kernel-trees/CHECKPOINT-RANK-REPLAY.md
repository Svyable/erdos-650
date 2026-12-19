# Rank replay checkpoint

This wires rank-only coverage and family shards into the same replay driver.
Family shard code is ported from #119 at 4fd64ec1f690ba70724a8e555b368065a3c3c9a2.
Every shard keeps its absolute offset; reassembly proves the original famsOK
predicate, with no change to certificate format or checker semantics. The
offset-reset control proves a malformed shard would pass at the wrong offset.
Set F3_FAMILY_ROWS=0 to disable family sharding. Tiny unsharded tables keep
the original family check.

For a full independent rung, supply all representatives printed by
F3_NMAX=<marks> F3_RANK_ONLY=1 F3_MIRROR=1 coverage.py --required; then run
check.sh with those settings, F3_COVERAGE=1, and the JSON files. Use a separate
work directory from the other rung and leave F3_CLOSE unset. Rank assembly
checks every profile, including explicit strict obligations. Use
the existing apex assembly guide to compose the independently compiled full rungs.

## Verified checkpoints

* Pinned Lean 4.33.1/Mathlib 0df444a, warnings fatal. Built all four required
  10-mark profiles with the sharded rank driver and audited
  KernelRank10.closes_rank. Removing strict P10_2_8_1 failed to synthesize
  Closed 10 2 8 true, even with its loose counterpart present.
* The saved P14_3_8_0 input (15 labels, 1,521 nodes) rebuilt with 24 table
  rows/shard, 128 family rows/shard, CH=1000, G=2. Separately compiled
  P14_6_11_0.closed by exact loose reflection. Both closure declarations
  use standard axioms only. SHA-256:
  67eba90b80c7ac07ab3a69ae1be0c7ff9ed3173e6b85a235a13894e621bdccaf.
* These are two profiles, not an entire 15- or 16-label rung. No claim that
  f3(16)=16 or that 17 is the exact first failure yet.

Replay the checkpoint (after setting F3_MATHLIB to cached pinned Mathlib):
```sh
cd research/f3-kernel-trees
F3_FAMILY_ROWS=128 CH=1000 G=2 F3_JOBS=2 bash check.sh replay/p_14_3_8_0.json
```
The recorded mirror example imports the resulting checked profile:
compile it on the same Lean path after compiling PacketMirror.

## Retry a heavy direct profile without rebuilding successful shards

Set `F3_RESUME=1`, `F3_BASE` to the pinned prebuilt checker, and
`F3_WORK` to a fresh persistent directory for one direct profile. For a
retry, keep the same input, checker, work directory and sharding settings.
You can lower `F3_JOBS` after an out-of-memory kill. The driver rejects
changed inputs or prepared Lean sources and publishes compiler outputs
only after a successful compile. Do not run two retries in the same
directory or use this local mode to consume proof objects from elsewhere.

Pinned control: a fresh, sharded `P9_2_7_0` replay reached `.closed`.
Deleting `Root.olean` and `All.olean` made the retry rebuild only those
two modules while preserving the prior table and base objects. The axiom
audit passed again. Changing either the input JSON or a prepared Lean
source was rejected before compilation.
