import RungApex
import StrictReflect

set_option autoImplicit false
namespace KernelBridge
open PacketSixteen WindowBudget Erdos650Three

def RankedClosesProfile (n L H : ℕ) (s : Bool) : Prop :=
  ∀ (k : ℤ) (D A : Marks) (x : ℕ → ℤ),
    Ranked k D A x n L H s → D.card = (if s then n else n+1) → False

def RankedClosesRank (n : ℕ) : Prop :=
  ∀ L H : ℕ, 0 < L → L < H → H < n → ∀ s, RankedClosesProfile n L H s

theorem liftProfile {n L H : ℕ} {s : Bool}
    (d : ∀ (x : ℕ → ℤ) (S : Family),
      Model x n L H s S → Search n L H s (if s then n else n+1) S → False) :
    RankedClosesProfile n L H s := by
  intro k D A x r sz
  obtain ⟨S,c,m⟩ := r.model
  rw [sz] at c
  exact d x S m ⟨c,m.candidate.uniqueL,m.candidate.uniqueR,m.candidate.shape,
    fun _ _ _ _ _ _ a b => (m.candidate.order _ _ _ (.inl a) _ _ _ (.inl b)).1⟩

theorem ranked_covers_succ (m : ℕ) (old : RankedCovers m)
    (next : RankedClosesRank (m+1)) : RankedCovers (m+1) := by
  intro n L H hn s k D A x r sz
  by_cases h : n ≤ m
  · exact old n L H h s k D A x r sz
  · have heq : n = m+1 := by omega
    subst n
    exact next L H r.frame.sizes.1 r.frame.sizes.2.1 r.frame.sizes.2.2 s k D A x r sz

theorem first_failure_of_ranked_top (lower : Covers 14) (top : RankedClosesRank 15) :
    IsLeast {m : ℕ | f3 m < m} 17 :=
  first_failure_of_ranked_closes (ranked_covers_succ 14 lower.ranked top)

end KernelBridge

#print axioms KernelBridge.liftProfile
#print axioms KernelBridge.ranked_covers_succ
#print axioms KernelBridge.first_failure_of_ranked_top
