# Erdős #650: open-3N staging only

The target is `KernelClosure.first_failure : IsLeast {m : ℕ | f3 m < m} 17`.
This is a variant with an **open** interval of length 3N, not the original 2N statement.
The Challenge spells out both definitions; the comparator selects just the theorem.

## What this branch tests

The 17-label obstruction is rebuilt from source on Lean v4.35.0-rc2 and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. The smoke checks only `f3 17 < 17`.
No prebuilt research oleans or donor artifacts are imported. Success is not
a proof of first failure: the lower side still requires coverage through 16.

`Open3N/` ports the witness sources from
[`8724526`](https://github.com/Svyable/erdos-650/tree/87245268976c52077e8955362088b1c0291a4535/research/f3-crt-counterexample),
with module boundaries and the non-17 witnesses omitted from FinalGadgets.
`Challenge.lean`'s target is copied from the closure target and intentionally
has the allowed Challenge placeholder. There is deliberately **no Solution
module** yet; the comparator cannot validate a placeholder submission.

## Before submitting

1. Verify all 26 donors and the exact-head closure, including genuine missing-import rejections.
2. Rebuild the lower cover and final theorem from durable source on this pinned pair.
   Smoke-test a real donor on this toolchain before launching the full port.
3. Add the Solution module that exports the named theorem without importing Challenge.
   Run clean build, Comparator, and independent checks; audit transitive axioms.
4. Export a minimal standalone public snapshot with dependency lockfile, provenance
   and source-cleared root Apache-2.0 license. Scan every Lean source for module
   headers and size limits. Record the immutable full SHA on the intake form,
   not as a self-reference in the commit. This staging branch is not for intake.
