/-
  Erdős Problem 650 — Challenge (Palomar-style package).

  Definition and theorem statements copied from
  `FormalConjectures/ErdosProblems/650.lean`
  (google-deepmind/formal-conjectures, `main` 9c07ad10, fetched live
  2026-12-11), where all three are still `sorry`. `parts.i` carries a
  `formal_proof` link there to Woett/Lean-files (the ported proof in
  `Solution/Port.lean`); `parts.ii` and `variants.erdos_selfridge`
  have no link. A full Palomar registry scan on 2026-12-11 (2,577
  entries) found exactly one entry for problem 650:
  `erdos_650.variants.erdos_suranyi` (PALOMAR-2026-12-04-000087),
  which is therefore NOT claimed here. No entry covers the three
  theorems below.

  Classical results, formalized/ported — not new mathematics.
  `Solution.lean` proves the theorems; it does not import this file
  (Palomar convention: the comparator checks the two agree).
-/
module

public import Mathlib

@[expose] public section

namespace Erdos650

/--
`f m` is the largest `r` such that whenever `A ⊆ {1, …, N}` has `m` elements, every interval
in `[1, ∞)` of length `2 * N` contains `r` distinct integers `b 0, …, b (r - 1)`, each `b i`
being divisible by some `a i ∈ A`, where `a 0, …, a (r - 1)` are distinct. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

theorem erdos_650.parts.i (m : ℕ) : f m = min m ⌈2 * Real.sqrt m⌉₊ := by
  sorry

theorem erdos_650.parts.ii : ¬ ∀ m : ℕ, (f m : ℝ) ≤ Real.sqrt m := by
  sorry

theorem erdos_650.variants.erdos_selfridge (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  sorry

end Erdos650
