import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- The definitions and basic lemmas below are the canonical F3Nine.lean
section, with the finite form of the Hall import. -/
set_option autoImplicit false
namespace Erdos650Three

def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}

noncomputable def Neighbors (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌈x + 3 * (N : ℝ)⌉₊ + 1)).filter
    (fun b => (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b)

theorem mem_neighbors {N : ℕ} {x : ℝ} {a b : ℕ} :
    b ∈ Neighbors N x a ↔
      (b : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ)) ∧ a ∣ b := by
  classical
  unfold Neighbors
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have hc : (b : ℝ) ≤ (⌈x + 3 * (N : ℝ)⌉₊ : ℝ) :=
      le_trans (le_of_lt h.1.2) (Nat.le_ceil _)
    exact Nat.lt_succ_of_le (by exact_mod_cast hc)

theorem good_le {m r : ℕ} (h : Good m r) : r ≤ m := by
  classical
  obtain ⟨a, b, ha, hb, hm, hi, hd⟩ :=
    h m (Finset.Icc 1 m) (by rfl) (by simp) 1 (by norm_num)
  let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i, hm i⟩
  have ha' : Function.Injective a' := fun i j hij => ha (congrArg Subtype.val hij)
  have hc := Fintype.card_le_of_injective a' ha'
  simpa using hc

theorem f3_le (m : ℕ) : f3 m ≤ m := by
  unfold f3
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro N A hA hm x hx
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  · intro r hr
    exact good_le hr


#print axioms f3_le
end Erdos650Three
namespace Erdos650Three

def intNeighbors (N X a : ℕ) : Finset ℕ :=
  (Finset.Ioo X (X+3*N)).filter (fun b => a∣b)

end Erdos650Three
