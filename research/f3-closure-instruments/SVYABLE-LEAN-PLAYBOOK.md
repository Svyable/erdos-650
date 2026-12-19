# Svyable Lean research playbook

Think like a beginner who questions the obvious and an engineer who ships a proof. Optimize for a real closure, a decisive falsifier, or a reduction that exposes the exact wall. Don't optimize for lemma count.

**Target card:** exact conjecture and source; original problem versus variant; quantifiers, domains and boundary conventions; repo, branch, base SHA, Lean pin; expected final declaration; accepted status and criteria for claiming closure.

1. **Start where we finish.** Draw the dependency graph backward from the final Lean declaration. Match the statement to the source. Make every unproved implication an explicit premise. Name the first missing implication that would change the verdict, and the cheapest test that could kill it.
2. **Look at the shadow.** Draw the object before naming it. Project onto ranks, residues, distances, endpoints, or a boundary state. Name what was forgotten. Search for two different objects with the same shadow and opposite outcomes. Reuse a certificate only after Lean proves that it lifts to every full object it claims to cover.
3. **Mirror, flip, meet.** Try the converse, contrapositive, and negation separately. Transport the witness under reflection, not just the picture. Work backward from a counterexample and forward from established lemmas; at the seam show the interfaces agree. Prove the involution before counting one side for both.
4. **Recursive formalization: meet, then bisect again.** Split at the exact seam, using half-open ranges [lo, mid) and [mid, hi) where appropriate. Prove certified children cover the parent and an uncovered case survives in a child. Test just below, at, and above the cut; remove the seam and require rejection. If both directions miss the same leaf, change the invariant. Finite coverage is not infinite uniformity.
5. **Spiderweb, not hydra.** Prefer a shared lemma over repeated cases. Use small boundaries only if they retain every crossing constraint; pairwise agreement need not give a global witness. Run cheap probes on many real slices. Compare the two strongest surviving routes using end-to-end proof cost.
6. **Grow traps.** Assume sharpness and derive its forced shape, then test whether it exists. Attack equality, degenerate cases, boundary signs, omitted witnesses, malformed certificates, missing imports and shards, and near-extremal examples. If a trap kills a shortcut, record the smallest counterexample and what still survives.
7. **Stack dominoes.** Separate untrusted witness search from a small sound checker. Give the final declaration explicit obligations early. Archive exact inputs, check cross-shard edges and imports, and reuse independently audited proof terms. Transport across a family only by a proved semantic bridge.
8. **Build a restartable kernel pipeline.**
   - Separate *logical coverage shards* from *retry checkpoints*. Keep the proof's partition; subdivide only within one shard. Save each successful piece as soon as its checks pass. A runner exit preserves no work that wasn't saved and verified.
   - A plan identifies work; a receipt binds it to the exact ordered module list, source/inputs, checker and prerequisite builds, Lean version, and artifact digests. On recovery reject stale, duplicate, missing, foreign, or corrupt pieces. Join requires exact module coverage before the usual Root/All (or equivalent) replay. No artifact is a substitute for proof.
   - Distinguish runner death, dependency/toolchain failure, elaboration failure, incomplete target coverage, and independent checker/comparator failure. Retry only failed infrastructure work. Fix actual Lean errors; add dedicated replay for checks that never built the target. Keep healthy siblings running.
   - Measure peak RAM, wall time to the slowest piece, and verified work lost on retry. Start heavy recovery at one process; raise concurrency only on measured headroom. Before new infrastructure, prove checkpoint recovery on a real slice, and test both the recovered and clean paths. For shared proof reuse, require one timed comparison on two real profiles.
9. **Test the test.** Match exact statement, exact commit, exact declaration, and exact workflow that built it. Build warning-fatal, require zero admissions and standard transitive axioms, and independently replay the release theorem. Deliberately delete a required import or checkpoint and mutate one handoff. Green metadata, a Python-only check, or a sample build is not a proof of the final statement. Separate original math, donor transport, and finite evidence.
10. **Land, don't hype.** Commit checked progress to the approved research branch; keep upstream/Palomar actions behind the user's approval. Report one verdict per lane: **THEOREM / FALSIFIER / EXACT WALL**. Give the exact statement, declaration, SHA, replay, and remaining gap. Don't equate a finite variant with the original problem.

## #650: immediate application

Keep the existing modulo-28 donor split. Use the exact `modules.txt` in the prepared donor workspace:

```sh
node plan-checkpoints.mjs modules.txt P15_4_11_0 0 28 12 > checkpoint-plan.json
```

The helper only plans: it mirrors the existing ordered `Q/Root` selection and then cuts the selected shard into small batches. It rejects ambiguous module lists. It does not compile, certify, pack or upload anything; its list hash is not a full proof receipt. The older 512-way pilot used a different partition and its receipts cannot substitute for a modulo-28 shard.

To activate on an isolated recovery workflow: pin the original raw tree, base/checker build and generated sources; exercise one serial batch with `F3_JOBS=1`; persist and revalidate each batch's exact files and provenance; check the join rejects one missing, one duplicate, and one altered receipt; repack as the original shard and reuse the successful siblings. Keep the existing full coverage check and Root/All assembly. The last gates are warning-fatal replay of `KernelRankedRank15.closes_rank` and `KernelClosure.first_failure` with only standard axioms and an independent check. This is the open-3N variant, not the original 2N problem.
