import StrictCut
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve
namespace Thirteen

/-- A saturated cut is stronger than the cardinal bound: every actual
pair in the open rectangle is the assigned strict slot of an actual label. -/
def FullCut (S G : Finset ℤ) (c N : ℤ) : Prop :=
  ∀ u v : ℤ, 0<u → u<N → 0<v → v<N → c-u∈G → c+v∈G →
    ∃ a∈S.erase N, slot c N a=(u,v)

theorem full_of_card {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N)
    (c : ℤ) (hc : k+N≤c ∧ c≤k+2*N)
    (heq : (S.erase N).card=(beforeCut G c N).card*(afterCut G c N).card) :
    FullCut S G c N := by
  classical
  let f (a : ℤ) := (c-(slot c N a).1,c+(slot c N a).2)
  have valid : ∀ a∈S.erase N, 0<a ∧ a<N := by
    intro a ha
    obtain ⟨hn,hs⟩ := Finset.mem_erase.mp ha
    have := h.labels a hs
    omega
  have hs : (S.erase N).image f ⊆ beforeCut G c N ×ˢ afterCut G c N := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hb,hd,he⟩ := slot_valid (c:=c) (valid a ha)
    have hm := h.multiples a (Finset.mem_of_mem_erase ha)
    change (c-(slot c N a).1,c+(slot c N a).2) ∈ beforeCut G c N ×ˢ afterCut G c N
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hm _ (by omega) (by omega) hd,by omega,by omega⟩,
       Finset.mem_filter.mpr ⟨hm _ (by omega) (by omega) he,by omega,by omega⟩⟩
  have hi : Set.InjOn f (S.erase N : Set ℤ) := by
    intro a ha b hb hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    dsimp [f] at h1 h2
    exact slot_injective (c:=c) (valid a ha) (valid b hb) (Prod.ext (by omega) (by omega))
  have hf : (S.erase N).image f = beforeCut G c N ×ˢ afterCut G c N := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_image_of_injOn hi,Finset.card_product,heq]
  intro u v hu huN hv hvN hgu hgv
  have hp : (c-u,c+v) ∈ beforeCut G c N ×ˢ afterCut G c N :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hgu,by omega,by omega⟩,
      Finset.mem_filter.mpr ⟨hgv,by omega,by omega⟩⟩
  rw [← hf] at hp
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hp
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp [f] at h1 h2
  exact ⟨a,ha,Prod.ext (by omega) (by omega)⟩

theorem erased_valid {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) {a : ℤ} (ha : a∈S.erase N) : 0<a ∧ a<N := by
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
  have := h.labels a hm
  omega

theorem ordinary_shape {c N a : ℤ} (hn : c%a≠0) :
    slot c N a=(c%a,a-c%a) := by simp [slot,hn]

/-- In a full cut, a small dividing label would force the other asymmetric
cell to belong to 3a. Then the symmetric (3a,3a) cell cannot be occupied. -/
theorem no_small_anchor {S G : Finset ℤ} {k N c a : ℤ}
    (h : Window S G k N) (hc : k+N≤c ∧ c≤k+2*N)
    (hf : FullCut S G c N) (ha : a∈S.erase N)
    (hd : a∣c) : N≤2*a := by
  classical
  have hav := erased_valid h ha
  have hz : c%a=0 := Int.emod_eq_zero_of_dvd hd
  by_contra! hsmall
  have marks (j : ℤ) (hj : 0<j*a ∧ j*a<N) :
      c-j*a∈G ∧ c+j*a∈G := by
    have hjd : a∣j*a := Int.dvd_mul_left j a
    have hm := h.multiples a (Finset.mem_of_mem_erase ha)
    exact ⟨hm _ (by omega) (by omega) (Int.dvd_sub hd hjd),
      hm _ (by omega) (by omega) (Int.dvd_add hd hjd)⟩
  have h1 := marks 1 (by simp; omega)
  have h2 := marks 2 (by omega)
  simp only [one_mul] at h1
  obtain ⟨b,hb,hbs,hbn⟩ : ∃ b∈S.erase N, b=3*a ∧ c%b≠0 := by
    by_cases hs : slot c N a=(a,2*a)
    · obtain ⟨b,hb,he⟩ := hf (2*a) a (by omega) hsmall hav.1 hav.2 h2.1 h1.2
      have hbv := erased_valid h hb
      have hnb : c%b≠0 := by
        intro hzb
        rcases anchor_shape (N:=N) hzb with ⟨hs',_⟩|⟨hs',_⟩|⟨hs',_⟩
        · rw [hs',Prod.mk.injEq] at he
          omega
        · rw [hs',Prod.mk.injEq] at he
          omega
        · have hba : b=a := by rw [hs',Prod.mk.injEq] at he; omega
          subst b
          rw [hs,Prod.mk.injEq] at he
          omega
      have hbe : b=3*a := by rw [ordinary_shape (N:=N) hnb,Prod.mk.injEq] at he; omega
      exact ⟨b,hb,hbe,hnb⟩
    · have hs' : slot c N a=(2*a,a) := by
        rcases anchor_shape (N:=N) hz with ⟨_,hlarge⟩|⟨he,_⟩|⟨he,_⟩
        · omega
        · exact False.elim (hs he)
        · exact he
      obtain ⟨b,hb,he⟩ := hf a (2*a) hav.1 hav.2 (by omega) hsmall h1.1 h2.2
      have hbv := erased_valid h hb
      have hnb : c%b≠0 := by
        intro hzb
        rcases anchor_shape (N:=N) hzb with ⟨hs'',_⟩|⟨hs'',_⟩|⟨hs'',_⟩
        · rw [hs'',Prod.mk.injEq] at he
          omega
        · have hba : b=a := by rw [hs'',Prod.mk.injEq] at he; omega
          subst b
          rw [hs',Prod.mk.injEq] at he
          omega
        · rw [hs'',Prod.mk.injEq] at he
          omega
      have hbe : b=3*a := by rw [ordinary_shape (N:=N) hnb,Prod.mk.injEq] at he; omega
      exact ⟨b,hb,hbe,hnb⟩
  have hbv := erased_valid h hb
  have h3 := marks 3 (by omega)
  obtain ⟨q,hq,hqe⟩ := hf (3*a) (3*a) (by omega) (by omega) (by omega) (by omega) h3.1 h3.2
  have hqv := erased_valid h hq
  have hbd : b∣c := by
    by_cases hqz : c%q=0
    · rcases anchor_shape (N:=N) hqz with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
      · have hqb : q=b := by rw [he,Prod.mk.injEq] at hqe; omega
        exact hqb ▸ Int.dvd_of_emod_eq_zero hqz
      · rw [he,Prod.mk.injEq] at hqe
        omega
      · rw [he,Prod.mk.injEq] at hqe
        omega
    · have hqeq : q=2*b := by rw [ordinary_shape (N:=N) hqz,Prod.mk.injEq] at hqe; omega
      obtain ⟨_,hdiv,_⟩ := slot_valid (c:=c) hqv
      rw [hqe] at hdiv
      have hbq : b∣q := ⟨2,by rw [hqeq]; ring⟩
      have hbd' := Int.dvd_trans hbq hdiv
      have hsum := Int.dvd_add hbd' (Int.dvd_refl b)
      change b ∣ c-3*a+b at hsum
      rwa [show c-3*a+b=c by omega] at hsum
  exact hbn (Int.emod_eq_zero_of_dvd hbd)

/-- Every cell in a saturated cut is ordinary except a symmetric cell
belonging to a label at least half the window scale. -/
theorem cell_classify {S G : Finset ℤ} {k N c u v : ℤ}
    (h : Window S G k N) (hc : k+N≤c ∧ c≤k+2*N)
    (hf : FullCut S G c N) (hu : 0<u) (huN : u<N)
    (hv : 0<v) (hvN : v<N) (hgu : c-u∈G) (hgv : c+v∈G) :
    (u+v∈S.erase N ∧ u+v<N ∧ (u+v)∣c-u ∧ (u+v)∣c+v) ∨
      (u=v ∧ N≤2*u) := by
  obtain ⟨a,ha,he⟩ := hf u v hu huN hv hvN hgu hgv
  have hav := erased_valid h ha
  by_cases hz : c%a=0
  · have hlarge := no_small_anchor h hc hf ha (Int.dvd_of_emod_eq_zero hz)
    have hs : slot c N a=(a,a) := by simp [slot,hz,show ¬ 2*a<N by omega]
    rw [hs,Prod.mk.injEq] at he
    exact Or.inr (by omega)
  · have hae : a=u+v := by rw [ordinary_shape (N:=N) hz,Prod.mk.injEq] at he; omega
    obtain ⟨_,hd,hd'⟩ := slot_valid (c:=c) hav
    rw [he] at hd hd'
    exact Or.inl ⟨hae ▸ ha,by omega,hae ▸ hd,hae ▸ hd'⟩

#print axioms full_of_card
#print axioms erased_valid
#print axioms ordinary_shape
#print axioms no_small_anchor
#print axioms cell_classify

end Thirteen
end Erdos650Twelve
