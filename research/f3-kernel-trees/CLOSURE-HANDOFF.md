# Open-3N closure handoff

**Goal:** `KernelClosure.first_failure : IsLeast {m : ℕ | f3 m < m} 17`.
This is the open-3N variant. The 17-label counterexample is already in the
bridge. A generated tree, an audit receipt, or one passing profile is not a
proof of the universal 16-label rung.

## Claude's lane: finish the 15-label rung

1. Start from the live head of #122, last verified at `617cc0d` with 34/37
   reported closures. If its ordinary `Rank14.lean` has already compiled
   and is reproducible, ship its build inputs and reuse it.
2. Otherwise, keep the existing compiled shards and replay the two still
   necessary direct 14-mark profiles: `P14_4_10_0` and `P14_4_11_1`.
   They are fixed by reflection. Do not regenerate either available tree.
3. For `P14_4_10_1`, reuse the audited theorem for its strict mirror
   `P14_5_11_1` via the ranked dispatcher. Do not try to use a strict
   reflected proof as an ordinary `ClosesRank 14` theorem. #121 archives a
   regenerated fallback input under
   `replay/pending/p_14_5_11_1.json.gz` (162,921 nodes, raw SHA-256
   `6dc2e83cab1a6e2fcaed4ff604453cde1c60e7dab46cad2612c63cac083c3380`).
   That fallback is generated, not yet replay-sealed. Prefer the existing
   audited donor if available.
4. Compile `RankedRank14.lean` with every required import and warnings
   fatal. Push the dispatcher and reproducible inputs or exact-head CI
   artifacts on #122, not just a profile count. Post the axiom audit and
   heads. Stop there rather than re-running #121's 16-label queue.

## Parallel lane on #121: finish the 16-label rung

The hard 15-mark donors `P15_6_11_1` and `P15_4_9_0` are saved under
`replay/pending/`; neither had a completed local audit when this handoff
was written. Run `ranked-coverage.py 15 --required` for the preferred
donors. Once `RankedRank15.lean` checks in its entirety, compose it with
certified lower coverage through 13 marks and the completed 14-mark
dispatcher. See [ranked assembly](RANKED-ASSEMBLY.md).

Use Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`,
warnings fatal, zero sorry, and standard axioms only. On retries, preserve
valid shards, lower `F3_JOBS` if memory bound, and distinguish generated
inputs, checked `.closed` declarations, and a compiled full dispatcher.
