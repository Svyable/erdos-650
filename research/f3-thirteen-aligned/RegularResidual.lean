import DeficitReflection
import AlignedThirteen

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve.Thirteen

def ResidualProfile (l m r : ℕ) : Prop :=
  (l=3 ∧ m=5 ∧ r=4) ∨ (l=3 ∧ m=6 ∧ r=3) ∨
  (l=4 ∧ m=4 ∧ r=4) ∨ (l=4 ∧ m=5 ∧ r=3)

/-- The twelve theorem enforces exact height of the deficient neighborhood,
not merely an upper bound on its cardinality. -/
theorem regular_thirteen_exact_card {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hreg : ∀ a∈S,a<N ∨ ¬ N∣k) (hbad : G.card≤12) : G.card=12 := by
  by_contra! hn
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show 12≤S.card by omega)
  have hwin : Window T G k N :=
    ⟨fun a ha => h.labels a (hTS ha), h.interior,
      fun a ha => h.multiples a (hTS ha)⟩
  exact regular_twelve_window hwin hN hT (fun a ha => hreg a (hTS ha)) (by omega)

/-- Every genuine thirteen-label deficient window must be regular and have
one of four actual strip profiles. All fields refer to the same S,G,k,N. -/
theorem thirteen_obstruction_profile {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13) (hbad : G.card≤12) :
    (∀ a∈S,a<N ∨ ¬ N∣k) ∧ G.card=12 ∧
      ResidualProfile (Lcut G k N).card (Mcut G k N).card (Rcut G k N).card := by
  classical
  have hreg : ∀ a∈S,a<N ∨ ¬ N∣k := by
    intro a ha
    by_cases hlt : a<N
    · exact Or.inl hlt
    have hv := h.labels a ha
    have he : a=N := by omega
    refine Or.inr ?_
    intro hd
    have hh := aligned_thirteen h hN hS (he ▸ ha) hd
    omega
  have hG := regular_thirteen_exact_card h hN hS hreg hbad
  let L := Lcut G k N
  let M := Mcut G k N
  let R := Rcut G k N
  let E := cutEdges S G (k+N)
  let F := cutEdges S G (k+2*N)
  have hg : Geometry L M R E F := actual_geometry h hN hreg
  have hE : E.card=13 := (cut_card h hN hreg _ (Or.inl rfl)).trans hS
  have hF : F.card=13 := (cut_card h hN hreg _ (Or.inr rfl)).trans hS
  have ht : L.card+M.card+R.card=12 := (cut_partition G k N hN).2.trans hG
  have h₁ := Finset.card_le_card hg.left_sub
  have h₂ := Finset.card_le_card hg.right_sub
  rw [hE,Finset.card_product] at h₁
  rw [hF,Finset.card_product] at h₂
  have hLn : L.Nonempty := Finset.card_pos.mp (by
    by_contra! hh
    simp [show L.card=0 by omega] at h₁)
  have hRn : R.Nonempty := Finset.card_pos.mp (by
    by_contra! hh
    simp [show R.card=0 by omega] at h₂)
  have h₃ := extreme_capacity hg hLn hRn
  have h₄ := suffix_cut_capacity hg hLn
  have h₅ := prefix_cut_capacity hg hRn
  rw [hE,hF] at h₃ h₄ h₅
  exact ⟨hreg,hG,regular_thirteen_profiles _ _ _ ht h₁ h₂ (by omega) h₄ h₅⟩

/-- Exact remaining assertion on actual windows, rather than a relaxation. -/
def RegularResidual : Prop :=
  ∀ (S G : Finset ℤ) (k N : ℤ), Window S G k N → 0<N → S.card=13 →
    (∀ a∈S,a<N ∨ ¬ N∣k) → G.card=12 →
    ResidualProfile (Lcut G k N).card (Mcut G k N).card (Rcut G k N).card → False

theorem thirteen_windows_iff_residual :
    (∀ (S G : Finset ℤ) (k N : ℤ), Window S G k N → S.card=13 → 13≤G.card) ↔
      RegularResidual := by
  constructor
  · intro hh S G k N h _ hs _ hG _
    have hc := hh S G k N h hs
    omega
  · intro hh S G k N h hs
    by_contra! hn
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    have hN : 0<N := by have := h.labels a ha; omega
    obtain ⟨hr,hG,hprof⟩ := thirteen_obstruction_profile h hN hs (by omega)
    exact hh S G k N h hN hs hr hG hprof

#print axioms regular_thirteen_exact_card
#print axioms thirteen_obstruction_profile
#print axioms thirteen_windows_iff_residual
end Erdos650Twelve.Thirteen
