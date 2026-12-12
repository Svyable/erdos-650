import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Endpoint

/-- A nonexceptional exact three-multiple block lies strictly in the
three thirds. It avoids both internal boundary anchors, including
when a = N and the first multiple is unaligned. -/
theorem strict_thirds {N x a c : ℤ} (_ha : 0 < a) (haN : a ≤ N)
    (hc : x < c ∧ c ≤ x+a)
    (hne : ¬ (a=N ∧ c=x+N))
    (hgood : x+3*N ≤ c+3*a) :
    c < x+N ∧ x+N < c+a ∧ c+a < x+2*N ∧
      x+2*N < c+2*a ∧ c+2*a < x+3*N := by
  omega

/-- Seven coordinate points support at most four transversal APs.
Any two coordinates determine the third. -/
theorem seven_points_four_triples (X Y Z : Finset ℤ)
    (P : Finset (ℤ × ℤ))
    (htotal : X.card + Y.card + Z.card ≤ 7)
    (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p ∈ P, 2*p.2-p.1 ∈ Z) : P.card ≤ 4 := by
  classical
  have hXY : P.card ≤ X.card * Y.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card hsub
  have hXZ : P.card ≤ X.card * Z.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p => (p.1,2*p.2-p.1))
    · intro p hp
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (hsub hp)).1,hAP p hp⟩
    · intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext
      · exact h1
      · dsimp at h1 h2
        omega
  have hYZ : P.card ≤ Y.card * Z.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p => (p.2,2*p.2-p.1))
    · intro p hp
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (hsub hp)).2,hAP p hp⟩
    · intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext
      · dsimp at h1 h2
        omega
      · exact h1
  by_contra! hbad
  have hX : X.card ≤ 7 := by omega
  have hY : Y.card ≤ 7 := by omega
  interval_cases X.card <;> interval_cases Y.card <;> omega

theorem exceptional_boundary_control :
    (0 : ℤ) < 1 ∧ 1 ≤ 0+1 ∧ 0+3*1 ≤ 1+3*1 ∧ ¬ (1 : ℤ) < 0+1 := by
  omega

theorem four_triples_control :
    let X : Finset ℤ := {0,2}
    let Y : Finset ℤ := {4,5}
    let Z : Finset ℤ := {6,8,10}
    let P : Finset (ℤ × ℤ) := {(0,4),(0,5),(2,4),(2,5)}
    X.card + Y.card + Z.card = 7 ∧ P.card = 4 ∧
      P ⊆ X ×ˢ Y ∧ (∀ p ∈ P, 2*p.2-p.1 ∈ Z) := by
  decide

#print axioms strict_thirds
#print axioms seven_points_four_triples
#print axioms exceptional_boundary_control
#print axioms four_triples_control
end Erdos650Endpoint
