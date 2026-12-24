import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem 650, open-3N variant: challenge statement

Mathlib-only challenge for the two-machine check (procedure after Andrew
Sutherland, https://math.mit.edu/~drew/abc-lean/procedure/index.html).
It imports nothing from this repository and states the theorem with
`sorry`. The checking machine builds this file from source and compares
it against an export of the solution; it never receives the solution's
source.

The set inside `sSup` is the formal-conjectures definition of `f`
(google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/650.lean`)
with the interval length `2 * N` replaced by `3 * N`. Call it `f₃ m`.
The theorem says `f₃ m < m` first happens at `m = 17`: `f₃ 17 < 17`, and
`f₃ m = m` (equivalently, not `< m`) for every `m < 17`.

The imports are the ones the solution's own definition file uses
(`research/f3-crt-counterexample/PinnedDefinitions.lean`), so the
statement elaborates to the same term.
-/

theorem Erdos650.erdos_650.variants.open_three_first_failure :
    IsLeast {m : ℕ |
      sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
        ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
          (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
          (∀ i, a i ∣ b i)} < m} 17 := by
  sorry
