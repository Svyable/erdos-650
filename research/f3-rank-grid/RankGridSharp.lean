import RankGridAdapter

namespace Erdos650RankAdapter
open Finset

/-- Eight is attained in the abstract distinct-gap AP model.
No claim that these eight APs are actual divisor-progressions. -/
theorem eight_attained :
    ∃ X Y Z : Finset ℤ, ∃ P : Finset (ℤ×ℤ),
      X.card+Y.card+Z.card=11 ∧ P.card=8 ∧ P⊆X×ˢY ∧
      (∀ p∈P,2*p.2-p.1∈Z) ∧
      Set.InjOn (fun p : ℤ×ℤ => p.2-p.1) (P:Set (ℤ×ℤ)) := by
  let X : Finset ℤ := {0,2,4,8}
  let Y : Finset ℤ := {12,14,15}
  let Z : Finset ℤ := {20,22,26,28}
  let P : Finset (ℤ×ℤ) := {(0,14),(2,12),(2,14),(2,15),(4,12),(4,15),(8,14),(8,15)}
  refine ⟨X,Y,Z,P,by decide,by decide,by decide,by decide,?_⟩
  have h : ∀ a∈P, ∀ b∈P, a.2-a.1=b.2-b.1 → a=b := by decide
  intro a ha b hb he
  exact h a ha b hb he

#print axioms eight_attained
end Erdos650RankAdapter
