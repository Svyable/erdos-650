import Apex
import Peel

/-! A coordinate-only obligation and a negative control using the CRT theorem. -/
set_option autoImplicit false
namespace ThreeEdge
open Erdos650Three

def GapBound (r : ℕ) : Prop :=
  ∀ n < r, ∀ N : ℤ, 0 < N → N ≤ 5 * (5 : ℤ)^n →
    ∀ x : Fin n → ℤ, (∀ i, 0 < x i ∧ x i < 3*N) → Function.Injective x →
      (gaps N x).card ≤ n

theorem gapBound_iff (r : ℕ) : GapBound r ↔ Coverage r := by
  constructor
  · intro b n hn G N hp hu x m
    have t := (graph_iff hp m.inside m.injective).mp ⟨G,m⟩
    exact t.not_ge (b n hn N hp hu x m.inside m.injective)
  · intro c n hn N hp hu x hi hx
    by_contra! t
    obtain ⟨G,m⟩ := (graph_iff hp hi hx).mpr t
    exact c n hn G N hp hu x m

theorem first_failure_of_gaps (h : GapBound 16) :
    IsLeast {m : ℕ | f3 m < m} 17 ∧ f3 17 = 16 ∧
    ∀ m, f3 m < m ↔ 17 ≤ m :=
  apex ((gapBound_iff 16).mp h)

theorem gaps_fail_at_seventeen : ¬ GapBound 17 := by
  intro h
  exact f3_seventeen_lt.not_ge (lower ((gapBound_iff 17).mp h) le_rfl)

end ThreeEdge
#print axioms ThreeEdge.gapBound_iff
#print axioms ThreeEdge.first_failure_of_gaps
#print axioms ThreeEdge.gaps_fail_at_seventeen
