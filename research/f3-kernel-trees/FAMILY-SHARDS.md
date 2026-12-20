# Optional family certificate sharding

This is a proof-checking refactor, not a new coverage theorem. The splitter preserves the input family list in order and changes neither the verifier predicates nor the tree-walk proof. The Lean proof checks each slice at its absolute offset against the same full adjacency and family-mask tables. The append lemma reassembles the existing `fok` obligation. The checked offset control shows why a slice must not restart its index at zero.

1. Generate the profile in a fresh work directory and run the table-sharded splitter from PR #118 (tested at `543db45ec41af2e12c72ba97589bc0e6a0fffec5`) with `TABLE_ROWS=24`.
2. Compile `FamilyShards.lean` against that checker's `TreeDefs.olean` and put it on the same Lean search path.
3. Run `python3 family-split.py "$work/P15_3_9_1" --rows 128` after the table splitter, before building `Base` or any dependent modules. The adapter is opt-in and is meant to run once on fresh generated sources.
4. Build the updated `modules.txt` with warnings fatal and audit the final `.closed` declaration as before. Passing `Base` alone is not a profile closure.

Controls: the 549-node `P15_2_10_0` passed the full sharded replay with only standard axioms. On strict `P15_3_9_1` (19,367 nodes, 560 vertices, 2,842 families), the original monolithic literal exceeded Lean's default 200,000 heartbeats in `Base`; all 23 family shards and the reassembled `Base` passed with the default budget. This isolates and removes that failure, but does not rule out downstream resource limits in tree chunks.
