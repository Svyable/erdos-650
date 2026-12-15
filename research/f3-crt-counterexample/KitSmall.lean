import KitCost
import Mathlib.Tactic.IntervalCases

namespace Erdos650Three
open Finset

def start8 : ℕ → ℕ
  | 1 => 8
  | 3 => 2
  | 6 => 4
  | 7 => 2
  | _ => 0

def start67 : ℕ → ℕ
  | 3 => 1
  | 6 => 2
  | _ => 0

theorem K_eight_le : K 8 ≤ 8 := by
  apply le_trans (K_le_of_kit (A := {0,2,4,5,8,9,10,16}) ?_) (show ({0,2,4,5,8,9,10,16}:Finset ℕ).card ≤ 8 by decide)
  exact ⟨Finset.Icc 1 8, start8, by decide, by decide⟩

theorem K_small_le (r : ℕ) (hr : r < 8) : K r ≤ r+2 := by
  interval_cases r
  · simp [K_zero]
  · apply le_trans (K_le_of_kit (A := {0,1,2}) ?_) (by decide)
    exact ⟨{1}, fun _ => 0, by decide, by decide⟩
  · apply le_trans (K_le_of_kit (A := {0,1,2,4}) ?_) (by decide)
    exact ⟨{1,2}, fun _ => 0, by decide, by decide⟩
  · apply le_trans (K_le_of_kit (A := {0,1,2,4,7}) ?_) (by decide)
    exact ⟨{1,2,3}, fun d => if d = 3 then 1 else 0, by decide, by decide⟩
  · apply le_trans (K_le_of_kit (A := {0,1,2,4,5,8}) ?_) (by decide)
    exact ⟨{1,2,3,4}, fun d => if d = 3 then 2 else 0, by decide, by decide⟩
  · apply le_trans (K_le_of_kit (A := {0,1,2,4,7,8,14}) ?_) (by decide)
    exact ⟨{1,2,3,4,6}, start67, by decide, by decide⟩
  · apply le_trans (K_le_of_kit (A := {0,1,2,4,7,8,14}) ?_) (by decide)
    exact ⟨{1,2,3,4,6,7}, start67, by decide, by decide⟩
  · apply le_trans (K_le_of_kit (A := {0,2,4,5,8,9,10,16}) ?_) (by decide)
    exact ⟨Finset.Icc 1 7, start8, by decide, by decide⟩

theorem K_add_two_of_subadd (hsub : ∀ a b, K (a+b) ≤ K a+K b) (m : ℕ) :
    K m ≤ m+2 := by
  have h8 : ∀ q, K (q*8) ≤ q*8 := by
    intro q
    induction q with
    | zero => simp [K_zero]
    | succ q ih =>
      rw [Nat.succ_mul]
      exact (hsub _ _).trans (Nat.add_le_add ih K_eight_le)
  have h₁ := h8 (m/8)
  have h₂ := K_small_le (m%8) (Nat.mod_lt _ (by decide))
  have hc : m/8*8 + m%8 = m := by omega
  calc
    K m = K (m/8*8 + m%8) := by rw [hc]
    _ ≤ K (m/8*8) + K (m%8) := hsub _ _
    _ ≤ m+2 := by omega

#print axioms K_eight_le
#print axioms K_small_le
#print axioms K_add_two_of_subadd
end Erdos650Three
