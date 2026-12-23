# Open-3N f₃ package prep (draft — not submitted)

**Exact label:** open-3N variant result, assembled in Lean 2026-12-20,
archival replay PASS 2026-12-22 (run 51199875345; see PRESERVATION.md). Not the original Erdős 650 open-2N
statement. No Palomar/upstream submission is made or claimed ready;
submission is Sven Hardy Benson's per-action decision.

## Theorem

```lean
KernelClosure.first_failure :
  IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17
```

i.e. the first failure of `f₃(m) = m` is at `m = 17`
(`f₃(16) = 16`, `f₃(17) < 17`, and `f₃(m) = m` for `m < 17`).

## Evidence on record

- Assembled 2026-12-20 in one pinned CI workspace (PRs #135/#148,
  width extension #150, source preservation #149), run 50579422593:
  all 26 donor imports present, deleting any one fails,
  `AXIOM_AUDIT_PASS 4 required, 174 audited`, standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`).
- Source archive (#149, run 50672883891): 22,757 Lean modules incl.
  all 26 donors, `FirstFailure.tar.zst` SHA-256
  `caf09f498aa64d0898024d64288ad08e7db34532cce5e9e9e36c4b1d5d21227f`,
  expires 2027-03-20. Donor artifacts of run 50579422593 expire
  2026-12-27.

## Archival replay (done 2026-12-22)

All donor/source artifacts preserved locally before the 2026-12-27
expiry (30 zips, 3.9 GB, 28/28 `inputs.json` digests verified) and
standalone archival replay PASS in run 51199875345: RankedRank15 +
`KernelClosure.first_failure` rebuilt warning-fatal on the pinned
toolchain from the preserved artifacts, all 26 donor-import negative
controls failed as required, axioms standard three only. Record:
`PRESERVATION.md`. Remaining before submission: prior-art/priority
audit and Sven's explicit go-ahead.

## License scope

The f₃ research lane (`research/`) is offered under Apache-2.0
(`LICENSE-APACHE-2.0.txt` in this directory), copyright Sven Hardy
Benson, except where a file carries its own attribution/license header,
which governs that file.

This does **not** license the repository root package:
`Solution/Port.lean` is Wouter van Doorn's formalization, ported with
attribution; its source repository carries no license file and the
original authors retain all rights there (see root `README.md`,
`PORT-CHANGES.md`, `formalization.yaml`). A repo-wide `LICENSE` file
must not be added until that is resolved — it would misstate rights
in the ported file.

## Draft metadata

`formalization-f3.yaml` in this directory is the draft registry
metadata for the f₃ result only, separate from the root
`formalization.yaml` (classical 2N port). It is not submitted.
Before any submission: archival replay above, prior-art/priority
audit for the 3N variant, and Sven's explicit go-ahead.
