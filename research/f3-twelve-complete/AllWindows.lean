import StrictCut

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace Erdos650Twelve

/-- With two anchors, each remaining label spends one slot on
each side. The middle interval has m-1 points after deletion. -/
theorem aligned_arithmetic (s l m r : ℕ) (hs : s≤12) (hL : 1≤l) (hM : 1≤m)
    (h₁ : s-1≤(l-1)*(m-1)) (h₂ : s-1≤(m-1)*r) : s≤l+m+r := by
  by_contra! hh
  have hm : m≤11 := by omega
  interval_cases m <;> omega

theorem aligned_window {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N)
    (hN : 0<N) (hs : S.card≤12) (hmem : N∈S) (hd : N∣k) : S.card≤G.card := by
  classical
  let L := Lcut G k N
  let M := Mcut G k N
  let R := Rcut G k N
  have hp : k+N∈L := Finset.mem_filter.mpr
    ⟨h.multiples N hmem _ (by omega) (by omega) (Int.dvd_add hd (dvd_refl _)),le_rfl⟩
  have hq : k+2*N∈M := Finset.mem_filter.mpr
    ⟨h.multiples N hmem _ (by omega) (by omega) (Int.dvd_add hd (Int.dvd_mul_left 2 N)),
     by omega,le_rfl⟩
  have hl : beforeCut G (k+N) N = L.erase (k+N) := by
    ext z
    simp only [beforeCut,L,Lcut,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨by omega,hz,by omega⟩
    · rintro ⟨hne,hz,hz'⟩
      have := h.interior z hz
      exact ⟨hz,by omega⟩
  have hm : afterCut G (k+N) N = M.erase (k+2*N) := by
    ext z
    simp only [afterCut,M,Mcut,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨by omega,hz,by omega⟩
    · rintro ⟨hne,hz,hz'⟩
      exact ⟨hz,by omega⟩
  have hm' : beforeCut G (k+2*N) N = afterCut G (k+N) N := by
    ext z
    simp only [beforeCut,afterCut,Finset.mem_filter]
    exact and_congr_right fun _ => by omega
  have hr : afterCut G (k+2*N) N = R := by
    ext z
    simp only [afterCut,R,Rcut,Finset.mem_filter]
    exact and_congr_right fun hz => by have := h.interior z hz; omega
  have h₁ := strict_cut h (k+N) (by omega)
  have h₂ := strict_cut h (k+2*N) (by omega)
  rw [hl,hm,Finset.card_erase_of_mem hp,Finset.card_erase_of_mem hq,
    Finset.card_erase_of_mem hmem] at h₁
  rw [hm',hm,hr,Finset.card_erase_of_mem hq,Finset.card_erase_of_mem hmem] at h₂
  rw [← (cut_partition G k N hN).2]
  exact aligned_arithmetic _ _ _ _ hs (Finset.card_pos.mpr ⟨_,hp⟩)
    (Finset.card_pos.mpr ⟨_,hq⟩) h₁ h₂

theorem small_arithmetic (s l m r : ℕ) (hs : s≤11) (hL : 1≤l) (hR : 1≤r)
    (hcap : s+s≤(l-1)*m+m*(r-1)+m+1) : s≤l+m+r := by
  by_contra! hh
  have hm : m≤10 := by omega
  interval_cases m <;> omega

/-- The extremal strip estimate of the regular case handles all smaller
Hall subsets at once. No induction on the matching number is needed. -/
theorem all_windows {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N)
    (hs : S.card≤12) : S.card≤G.card := by
  classical
  by_cases hpos : 0<S.card
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
    have hN : 0<N := by have := h.labels a ha; omega
    by_cases hal : N∈S ∧ N∣k
    · exact aligned_window h hN hs hal.1 hal.2
    have hreg : ∀ a∈S, a<N ∨ ¬ N∣k := by
      intro b hb
      by_cases hlt : b<N
      · exact Or.inl hlt
      have := h.labels b hb
      have he : b=N := by omega
      exact Or.inr (fun hd => hal ⟨he ▸ hb,hd⟩)
    by_cases he : S.card=12
    · by_contra! hn
      exact regular_twelve_window h hN he hreg (by omega)
    have hg := actual_geometry h hN hreg
    have hE := cut_card h hN hreg _ (Or.inl rfl)
    have hF := cut_card h hN hreg _ (Or.inr rfl)
    have h₁ := Finset.card_le_card hg.left_sub
    have h₂ := Finset.card_le_card hg.right_sub
    rw [hE,Finset.card_product] at h₁
    rw [hF,Finset.card_product] at h₂
    have hl : 0<(Lcut G k N).card := by
      by_contra! hh
      rw [show (Lcut G k N).card=0 by omega, zero_mul] at h₁
      omega
    have hr : 0<(Rcut G k N).card := by
      by_contra! hh
      rw [show (Rcut G k N).card=0 by omega, mul_zero] at h₂
      omega
    have hext := extreme_capacity hg (Finset.card_pos.mp hl) (Finset.card_pos.mp hr)
    rw [hE,hF] at hext
    rw [← (cut_partition G k N hN).2]
    exact small_arithmetic _ _ _ _ (by omega) hl hr hext
  · omega

#print axioms aligned_arithmetic
#print axioms aligned_window
#print axioms small_arithmetic
#print axioms all_windows
end Erdos650Twelve
