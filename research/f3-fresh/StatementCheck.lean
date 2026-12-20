import FirstFailure

/-- The first number of labels for which full matching can fail in
an open interval of length three times the label bound is seventeen. -/
theorem Erdos650.erdos_650.variants.open_three_first_failure :
    IsLeast {m : ℕ |
      sSup {r : ℕ | ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
        ∀ x : ℝ, 1 ≤ x →
        ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
          (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
          (∀ i, a i ∣ b i)} < m} 17 :=
  KernelClosure.first_failure

#print axioms Erdos650.erdos_650.variants.open_three_first_failure
