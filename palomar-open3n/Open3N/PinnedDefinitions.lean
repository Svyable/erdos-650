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

set_option warningAsError true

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
