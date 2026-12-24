import FirstFailure

/-!
Build-machine wrapper for the two-machine check. It restates the
challenge theorem (`research/f3-two-machine/challenge/Challenge.lean`)
word for word and proves it with `KernelClosure.first_failure`. Only the
export of this module's dependency closure leaves the build machine.

The second theorem states the same thing through the repository's own
`Erdos650Three.f3`; it is exported too, as a fallback target if the
inline statement ever fails to match.
-/

theorem Erdos650.erdos_650.variants.open_three_first_failure :
    IsLeast {m : ℕ |
      sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
        ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
          (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
          (∀ i, a i ∣ b i)} < m} 17 :=
  KernelClosure.first_failure

theorem Erdos650.erdos_650.variants.open_three_first_failure_f3 :
    IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17 :=
  KernelClosure.first_failure

#print axioms Erdos650.erdos_650.variants.open_three_first_failure
