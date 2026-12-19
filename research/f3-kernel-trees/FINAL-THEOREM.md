# Final open-3N statement: one import away

`FirstFailure.lean` states the target exactly:

```lean
theorem first_failure : IsLeast {m : ℕ | f3 m < m} 17
```

It imports `FirstFailureSkeleton` and `RankedRank15`. The skeleton imports
`Closure` (ordinary coverage through 13 marks plus the checked ranked
14-mark rung, so `f3 m = m` for `m ≤ 15`) and proves

```lean
theorem first_failure_of_rank15 (top : KernelBridge.RankedClosesRank 15) :
    IsLeast {m : ℕ | f3 m < m} 17
```

The 15-mark rung is a hypothesis here, not an axiom. The 17-label
counterexample (`f3_seventeen_lt`) and the downward step
(`SixteenApex.good_le`) are already inside `KernelBridge`.

`check-final.sh WORK` runs on a finished `F3_RANKED=14` workspace:

- compiles the skeleton warning-fatal and audits `ranked_covers`,
  `f3_exact` and `first_failure_of_rank15` (standard axioms only);
- removes each import of the skeleton, and of `FirstFailure` when it
  builds, and requires Lean to fail every time;
- if `RankedRank15.olean` is present, compiles `FirstFailure` and audits
  `KernelClosure.first_failure`; otherwise prints `BLOCKED` and, with
  `F3_REQUIRE_FINAL=1`, fails.

The `close-fifteen` job runs it after the 15-label build.

Local check on the e3f241b workspace (Lean 4.33.1, Mathlib 0df444a): the
skeleton compiled, dropping `import Closure` broke it, and the audit gave
`AXIOM_AUDIT_PASS 3 required, 142 audited, standard axioms only`. A control
with a mock `RankedRank15` built from an axiom compiled `FirstFailure`, both
of its imports proved necessary, and the audit rejected the mock axiom.
This does not prove the 15-mark rung or the first failure at 17.
