import KernelBridge

namespace KernelBridge
open PacketSixteen Erdos650Three

/-- Close exactly one rank, independently of every other rung. -/
def ClosesRank (n : ℕ) : Prop :=
  ∀ L H : ℕ, 0 < L → L < H → H < n →
    ∀ (s : Bool) (x : ℕ → ℤ) (S : Family),
    Model x n L H s S → Search n L H s (if s then n else n + 1) S → False

/-- Advance coverage by one rank without recompiling proofs at the old ranks. -/
theorem covers_succ (m : ℕ) (old : Covers m) (next : ClosesRank (m + 1)) :
    Covers (m + 1) := by
  intro n L H hn hL hLH hH s x S model search
  by_cases h : n ≤ m
  · exact old n L H h hL hLH hH s x S model search
  · have heq : n = m + 1 := by omega
    subst n
    exact next L H hL hLH hH s x S model search

/-- No lower rung needs discovery once Covers 13 has been certified. -/
theorem first_failure_of_top_rungs (lower : Covers 13)
    (r14 : ClosesRank 14) (r15 : ClosesRank 15) :
    IsLeast {m : ℕ | f3 m < m} 17 :=
  first_failure_of_closes (covers_succ 14 (covers_succ 13 lower r14) r15)

end KernelBridge

#print axioms KernelBridge.covers_succ
#print axioms KernelBridge.first_failure_of_top_rungs
