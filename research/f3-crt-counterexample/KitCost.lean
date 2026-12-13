import ProgressionTransport

namespace Erdos650Three
open Finset

/-- A finite progression kit with m distinct positive differences. -/
def APKit (m : ℕ) (A : Finset ℕ) : Prop :=
  ∃ (D : Finset ℕ) (p : ℕ → ℕ), D.card = m ∧
    ∀ d ∈ D, 0 < d ∧ p d ∈ A ∧ p d+d ∈ A ∧ p d+2*d ∈ A

noncomputable def K (m : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset ℕ, APKit m A ∧ A.card = n}

theorem standard_kit (m : ℕ) : APKit m (Finset.range (2*m+1)) := by
  refine ⟨Finset.Icc 1 m, fun _ => 0, by simp, ?_⟩
  intro d hd
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hd
  simp only [zero_add, Finset.mem_range]
  omega

theorem K_le_of_kit {m : ℕ} {A : Finset ℕ} (h : APKit m A) : K m ≤ A.card := by
  exact Nat.sInf_le ⟨A,h,rfl⟩

theorem K_hit (m : ℕ) : ∃ A : Finset ℕ, APKit m A ∧ A.card = K m := by
  have hn : {n : ℕ | ∃ A : Finset ℕ, APKit m A ∧ A.card = n}.Nonempty :=
    ⟨_, _, standard_kit m, rfl⟩
  exact Nat.sInf_mem hn

theorem K_zero : K 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact K_le_of_kit (A := ∅) (by
    exact ⟨∅,fun _ => 0,rfl,by simp⟩)

theorem f3_le_three_K (m : ℕ) : f3 m ≤ 3 * K m := by
  obtain ⟨A, ⟨D,p,hD,hcover⟩, hA⟩ := K_hit m
  rw [← hA, ← hD]
  exact f3_le_of_progression_cover D A p (fun d hd => (hcover d hd).2)

#print axioms K_hit
#print axioms f3_le_three_K
end Erdos650Three
