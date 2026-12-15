import Ferrers

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650Twelve.Thirteen

/-- Nine regular thirteen-point profiles survive the ordered-capacity test
for fourteen labels. Reflection swaps left and right entries. -/
def Profile14 (l m r : ℕ) : Prop :=
  (l=3 ∧ m=5 ∧ r=5) ∨ (l=3 ∧ m=6 ∧ r=4) ∨ (l=3 ∧ m=7 ∧ r=3) ∨
  (l=4 ∧ m=4 ∧ r=5) ∨ (l=4 ∧ m=5 ∧ r=4) ∨ (l=4 ∧ m=6 ∧ r=3) ∨
  (l=5 ∧ m=3 ∧ r=5) ∨ (l=5 ∧ m=4 ∧ r=4) ∨ (l=5 ∧ m=5 ∧ r=3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile14_certificate :
    ∀ l m r : Fin 14, l.val+m.val+r.val=13 →
      14≤l.val*m.val → 14≤m.val*r.val →
      28≤(l.val-1)*m.val+m.val*(r.val-1)+m.val+1 →
      14≤ferrersCount m.val r.val (l.val*m.val-14) →
      14≤ferrersCount m.val l.val (r.val*m.val-14) →
      Profile14 l.val m.val r.val := by
  unfold Profile14
  decide +kernel

theorem profile14_of_geometry {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hs : L.card+M.card+R.card=13)
    (hE : E.card=14) (hF : F.card=14) : Profile14 L.card M.card R.card := by
  have h₁ := Finset.card_le_card h.left_sub
  have h₂ := Finset.card_le_card h.right_sub
  rw [hE,Finset.card_product] at h₁
  rw [hF,Finset.card_product] at h₂
  have hLn : L.Nonempty := Finset.card_pos.mp (by
    by_contra! hc
    simp [show L.card=0 by omega] at h₁)
  have hRn : R.Nonempty := Finset.card_pos.mp (by
    by_contra! hc
    simp [show R.card=0 by omega] at h₂)
  have h₃ := extreme_capacity h hLn hRn
  have h₄ := suffix_ferrers_capacity h hLn
  have h₅ := prefix_ferrers_capacity h hRn
  rw [hE,hF] at h₃ h₄ h₅
  exact profile14_certificate ⟨L.card,by omega⟩ ⟨M.card,by omega⟩ ⟨R.card,by omega⟩
    hs h₁ h₂ (by omega) h₄ h₅

/-- Actual regular windows with fourteen labels and only thirteen marks
must have one of the nine listed profiles. No thirteen-case theorem is assumed. -/
theorem regular_profile14_of_window {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=14) (hG : G.card=13)
    (hreg : ∀ a∈S, a<N ∨ ¬ N∣k) :
    Profile14 (Lcut G k N).card (Mcut G k N).card (Rcut G k N).card :=
  profile14_of_geometry (actual_geometry h hN hreg)
    ((cut_partition G k N hN).2.trans hG)
    ((cut_card h hN hreg _ (Or.inl rfl)).trans hS)
    ((cut_card h hN hreg _ (Or.inr rfl)).trans hS)

#print axioms profile14_certificate
#print axioms profile14_of_geometry
#print axioms regular_profile14_of_window
end Erdos650Twelve.Thirteen
