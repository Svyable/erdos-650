module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Lattice.Nat

/-!
Verbatim statement definitions from Svyable/erdos-650 main at
d977b52b9428138d164adae07980a37262a88adc,
research/f3-triangles/F3Nine.lean, namespace Erdos650Three.
check_definitions.py verifies these blocks against that repository source.
No proof from the old module is imported.
-/
@[expose] public section

namespace Erdos650Three

def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}

end Erdos650Three

namespace KernelClosure
open Erdos650Three

/-- In the open-3N variant, the first exceptional set size is 17. -/
theorem first_failure : IsLeast {m : ℕ | f3 m < m} 17 := by
  sorry

end KernelClosure
