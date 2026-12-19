# Open-3N: certify the first failure

**Target:** in the open-3N model, prove `KernelClosure.first_failure :
IsLeast {m : ℕ | f3 m < m} 17`. This requires wiring the existing
17-label obstruction to a kernel-checked lower bound through 16. It is
not a claim about the original 2N problem.

## Evidence snapshot (Dec 18, 19:49 Chicago)

- [#122, earlier exact head daea6f7](https://github.com/Svyable/erdos-650/actions/runs/50421011309):
  `close-fourteen` passed; `close-fifteen` was cancelled, not refuted.
  [At e3f241b](https://github.com/Svyable/erdos-650/actions/runs/50427237350),
  the sample check passed, `close-fourteen` was running, and
  `close-fifteen` was skipped. Use theorem logs, not aggregate PR color.
- [#123](https://github.com/Svyable/erdos-650/pull/123) at d85ab57:
  verify and bridge passed. `RowCert.refutes_shadow` and
  `Model.reject_mirrorHit` transport leaf refutations; they do not certify
  profile enumeration or an entire tree.
- [#124](https://github.com/Svyable/erdos-650/pull/124): domino cuts reduced
  two control trees but grew a third. Use as opt-in search variants only.
- A reported fixed-slice family/vertex table cost of 136 s survived both
  Hall changes. The lookup-tree benchmark is pending; no speedup assumed.

## Critical path

1. **Make the final assembly fail closed.** On the pinned integration head,
   generate the required profile set from the existing coverage source and
   join against checked declarations, not generator JSON or a hand tally.
   Record each profile as count, direct, mirror with named donor, or missing.
   Require each mirror to cite the exact transport proof and donor theorem.
   Reject missing/duplicate entries and donors with no checked theorem.
   Drop one required entry and point one mirror to the wrong donor as
   negative controls. Reconcile all 16-label obligations by manifest; older
   counts on different heads are not additive.
2. **Bank 15 without restarting its generators.** In #122's lane, reuse
   passed artifacts at the same source/toolchain keys. Replay outstanding
   tree modules and combine them with the rank dispatcher. Time/log each
   module separately and isolate high-RSS shards. Require the exact
   `∀ m ≤ 15, f3 m = m` theorem and its axiom audit, not all generated.
3. **In parallel, finish only missing donor profiles for 16.** Start
   with a fresh manifest diff. Assign one donor per proved reflection pair;
   never spend a worker on its mirror. Prioritize the heaviest independent
   donor and the donor that discharges the most entries. Race baseline
   against the opt-in domino variant with a fixed budget only when
   generation dominates. Do not regenerate a usable exact certificate
   just to get fewer nodes.
4. **Remove fixed costs where measured.** Compare the lookup-tree family
   checker to the old checker on the same P15_3_9_0 certificate, and on a
   second hard donor. Record table/family, Q, and root time separately,
   plus peak RSS, cold and warm wall time. Require identical accepted
   theorem statements, rejected corrupted entry/index controls, and the
   pinned audit. Adopt only where full replay improves; if Q dominates,
   shard Q instead. Cache compiled modules only if source, transitive
   imports, toolchain, and compiler options match. Never substitute a cache
   hit for the final assembly or a claimed independent replay.
5. **Seal exact closure.** Compile the dispatcher and exact endpoint at
   one Git SHA with the repo-pinned Lean/Mathlib, warning-fatal, no
   admissions, and only standard axioms. Report 15 and 16 separately;
   use the 17 witness only once the lower side is accepted by Lean.

Checkpoint every accepted donor or transport in its owning draft. Preserve
the baseline and leave upstream FC/Palomar untouched. This document adds
no theorem or coverage claim.
