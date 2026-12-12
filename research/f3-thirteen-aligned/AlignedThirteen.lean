import Reflection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve.Thirteen

/-- The cardinal constraints for an aligned thirteen-label obstruction
leave precisely two fully saturated strict-strip profiles. -/
theorem aligned_profiles (l m r : ℕ)
    (hT : l+m+r≤10) (h₁ : 12≤l*m) (h₂ : 12≤m*r) :
    (l=2 ∧ m=6 ∧ r=2) ∨ (l=3 ∧ m=4 ∧ r=3) := by
  have hm : m≤10 := by omega
  interval_cases m <;> omega

/-- Both aligned thirteen-label profiles fail in actual arithmetic windows.
No upper bound on N or on k, and no numerical search hypothesis. -/
theorem aligned_thirteen {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=13)
    (hmem : N∈S) (hd : N∣k) : 13≤G.card := by
  classical
  by_contra! hbad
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
  have hsum : L₀.card+M₀.card+R₀.card≤10 := by omega
  have hs₀ : (S.erase N).card=12 := by rw [Finset.card_erase_of_mem hmem,hS]
  have h₁ := strict_cut h (k+N) (by omega)
  have h₂ := strict_cut h (k+2*N) (by omega)
  change (S.erase N).card≤L₀.card*M₀.card at h₁
  rw [hm'] at h₂
  change (S.erase N).card≤M₀.card*R₀.card at h₂
  rw [hs₀] at h₁ h₂
  have hprof := aligned_profiles _ _ _ hsum h₁ h₂
  have heq₁ : (S.erase N).card=(beforeCut G (k+N) N).card*(afterCut G (k+N) N).card := by
    change (S.erase N).card=L₀.card*M₀.card
    rcases hprof with ⟨hl,hm,hr⟩|⟨hl,hm,hr⟩ <;> rw [hs₀,hl,hm]
  have heq₂ : (S.erase N).card=(beforeCut G (k+2*N) N).card*(afterCut G (k+2*N) N).card := by
    rw [hm']
    change (S.erase N).card=M₀.card*R₀.card
    rcases hprof with ⟨hl,hm,hr⟩|⟨hl,hm,hr⟩ <;> rw [hs₀,hm,hr]
  have hE := full_of_card h (k+N) (by omega) heq₁
  have hF := full_of_card h (k+2*N) (by omega) heq₂
  have hMn : (afterCut G (k+N) N).Nonempty := Finset.card_pos.mp (by
    change 0<M₀.card
    rcases hprof with hp|hp <;> omega)
  have hRn : 2≤(afterCut G (k+2*N) N).card := by
    change 2≤R₀.card
    rcases hprof with hp|hp <;> omega
  obtain ⟨hc₁,hc₂⟩ := two_full_capacity h hN hE hF hMn hRn
  change M₀.card≤R₀.card+1 at hc₁
  change 3≤R₀.card → M₀.card≤R₀.card at hc₂
  rcases hprof with hp|hp
  · omega
  · have hh := hc₂ (by omega)
    omega

#print axioms aligned_profiles
#print axioms aligned_thirteen

end Erdos650Twelve.Thirteen
