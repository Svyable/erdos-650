import StrictCut
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Erdos650Twelve.Thirteen
/-- Two strict-strip profiles exhaust the aligned fourteen-label case. -/
theorem aligned_profiles14 (l m r : ℕ)
    (hT : l+m+r≤11) (h₁ : 13≤l*m) (h₂ : 13≤m*r) :
    (l=2 ∧ m=7 ∧ r=2) ∨ (l=3 ∧ m=5 ∧ r=3) := by
  have hm : m≤11 := by omega
  interval_cases m <;> omega

theorem aligned_profile14_of_window {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=14)
    (hmem : N∈S) (hd : N∣k) (hbad : G.card≤13) :
    let l := (beforeCut G (k+N) N).card
    let m := (afterCut G (k+N) N).card
    let r := (afterCut G (k+2*N) N).card
    (l=2 ∧ m=7 ∧ r=2) ∨ (l=3 ∧ m=5 ∧ r=3) := by
  classical
  let L := Lcut G k N
  let M := Mcut G k N
  let R := Rcut G k N
  let L₀ := beforeCut G (k+N) N
  let M₀ := afterCut G (k+N) N
  let R₀ := afterCut G (k+2*N) N
  have hp : k+N∈L := Finset.mem_filter.mpr
    ⟨h.multiples N hmem _ (by omega) (by omega) (Int.dvd_add hd (dvd_refl _)),le_rfl⟩
  have hq : k+2*N∈M := Finset.mem_filter.mpr
    ⟨h.multiples N hmem _ (by omega) (by omega) (Int.dvd_add hd (Int.dvd_mul_left 2 N)),
      by omega,le_rfl⟩
  have hl : L₀ = L.erase (k+N) := by
    ext z
    simp only [L₀,beforeCut,L,Lcut,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨by omega,hz,by omega⟩
    · rintro ⟨hne,hz,hz'⟩
      have := h.interior z hz
      exact ⟨hz,by omega⟩
  have hm : M₀ = M.erase (k+2*N) := by
    ext z
    simp only [M₀,afterCut,M,Mcut,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨by omega,hz,by omega⟩
    · rintro ⟨hne,hz,hz'⟩
      exact ⟨hz,by omega⟩
  have hm' : beforeCut G (k+2*N) N = M₀ := by
    ext z
    simp only [M₀,beforeCut,afterCut,Finset.mem_filter]
    exact and_congr_right fun _ => by omega
  have hr : R₀ = R := by
    ext z
    simp only [R₀,afterCut,R,Rcut,Finset.mem_filter]
    exact and_congr_right fun hz => by have := h.interior z hz; omega
  have hL₀ := congrArg Finset.card hl
  have hM₀ := congrArg Finset.card hm
  have hR₀ := congrArg Finset.card hr
  rw [Finset.card_erase_of_mem hp] at hL₀
  rw [Finset.card_erase_of_mem hq] at hM₀
  have hLpos := Finset.card_pos.mpr ⟨_,hp⟩
  have hMpos := Finset.card_pos.mpr ⟨_,hq⟩
  have hpartition := (cut_partition G k N hN).2
  change L.card+M.card+R.card=G.card at hpartition
  have hsum : L₀.card+M₀.card+R₀.card≤11 := by omega
  have hs₀ : (S.erase N).card=13 := by rw [Finset.card_erase_of_mem hmem,hS]
  have h₁ := strict_cut h (k+N) (by omega)
  have h₂ := strict_cut h (k+2*N) (by omega)
  change (S.erase N).card≤L₀.card*M₀.card at h₁
  rw [hm'] at h₂
  change (S.erase N).card≤M₀.card*R₀.card at h₂
  rw [hs₀] at h₁ h₂
  exact aligned_profiles14 _ _ _ hsum h₁ h₂
#print axioms aligned_profiles14
#print axioms aligned_profile14_of_window
end Erdos650Twelve.Thirteen
