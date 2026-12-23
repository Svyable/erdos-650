# Erdős 650 compactification by periodicity

**Exact label: THEOREM (mechanism), not a determination of `f(m)` or `f₃(m)`.**

For a fixed label list `A`, distinct labels hitting distinct multiples in
an integer-offset window `(n, n + W)` is periodic in `n` with any common
multiple `L` of the labels (`hits_add_period`). Therefore checking every
offset is equivalent to checking the finitely many residues `n < L`
(`forall_hits_iff_forall_lt`), for both the original width `W = 2N`
(`forall_hits_two_mul_iff`) and the open-3N width `W = 3N`
(`forall_hits_three_mul_iff`).

This is the compactness step that turns each fixed label set into a finite
certificate. The remaining wall is uniform control as the label set varies:
periods (lcm) grow fast, so compactness alone does not bound `f`/`f₃`.

Controls: positive (`[2]`, width 3, offset 1), falsifier (`[2]`, width 2,
offset 0), and boundary repetition at every even offset. Core-only
Lean 4.36.0, no Mathlib import, zero sorry/admit/native_decide; axiom audit
in `Audit.lean`, independent brute-force replay in `check.py`.
