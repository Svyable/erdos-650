import Extremal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Erdos650Twelve

/-- Exact closure under all multiples in the strict window, not a free graph. -/
structure Window (S G : Finset ℤ) (k N : ℤ) : Prop where
  labels : ∀ a ∈ S, 0<a ∧ a≤N
  interior : ∀ z ∈ G, k<z ∧ z<k+3*N
  multiples : ∀ a∈S, ∀ z, k<z → z<k+3*N → a∣z → z∈G

def Lcut (G : Finset ℤ) (k N : ℤ) := G.filter (· ≤ k+N)
def Mcut (G : Finset ℤ) (k N : ℤ) := G.filter (fun z => k+N<z ∧ z≤k+2*N)
def Rcut (G : Finset ℤ) (k N : ℤ) := G.filter (k+2*N < ·)

/-- A cut edge retains its literal arithmetic gap and divisibility. -/
def cutEdges (S G : Finset ℤ) (c : ℤ) : Finset Edge :=
  (G ×ˢ G).filter (fun e => e.1≤c ∧ c<e.2 ∧ e.2-e.1∈S ∧ (e.2-e.1)∣e.1)

theorem mem_cutEdges {S G : Finset ℤ} {c w t : ℤ} :
    (w,t)∈cutEdges S G c ↔ w∈G ∧ t∈G ∧ w≤c ∧ c<t ∧ t-w∈S ∧ (t-w)∣w := by
  simp only [cutEdges,Finset.mem_filter,Finset.mem_product,and_assoc]

theorem cut_gap_inj {S G : Finset ℤ} {c : ℤ}
    (_hS : ∀ a∈S, 0<a) :
    Set.InjOn (fun e : Edge => e.2-e.1) (↑(cutEdges S G c) : Set Edge) := by
  rintro ⟨w,t⟩ hw ⟨u,v⟩ hu he
  obtain ⟨_,_,hwc,hct,hs,hdiv⟩ := mem_cutEdges.mp hw
  obtain ⟨_,_,huc,hcv,_,hdiv'⟩ := mem_cutEdges.mp hu
  change t-w=v-u at he
  rw [← he] at hdiv'
  have hh : w=u := by
    rcases lt_trichotomy w u with h|h|h
    · have hd := Int.le_of_dvd (by omega : 0<u-w) (Int.dvd_sub hdiv' hdiv)
      omega
    · exact h
    · have hd := Int.le_of_dvd (by omega : 0<w-u) (Int.dvd_sub hdiv hdiv')
      omega
  exact Prod.ext hh (by omega)

private theorem last_multiple (c a : ℤ) (ha : 0<a) :
    a∣c-c%a ∧ c-c%a≤c ∧ c<c-c%a+a := by
  have h0 := Int.emod_nonneg c (by omega : a≠0)
  have h1 := Int.emod_lt_of_pos c ha
  refine ⟨?_,by omega,by omega⟩
  exact ⟨c/a,by have h := Int.emod_add_mul_ediv c a; omega⟩

private theorem endpoint_exception {k N a w : ℤ}
    (ha : 0<a ∧ a≤N) (hreg : a<N ∨ ¬ N∣k)
    (hw : w≤k+2*N) (hd : a∣w) : w+a<k+3*N := by
  by_contra! hn
  have he : a=N := by omega
  have hw' : w=k+2*N := by omega
  have hk : N∣k := by
    have hd' : N∣k+2*N := by simpa [he,hw'] using hd
    have h := Int.dvd_sub hd' (show N∣2*N from ⟨2,by ring⟩)
    simpa using h
  exact hreg.elim (fun hh => by omega) (fun h => h hk)

theorem cut_card {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hc : ∀ a∈S, a<N ∨ ¬ N∣k)
    (c : ℤ) (hcut : c=k+N ∨ c=k+2*N) :
    (cutEdges S G c).card=S.card := by
  classical
  have he : (cutEdges S G c).image (fun e => e.2-e.1)=S := by
    ext a
    constructor
    · intro hmem
      obtain ⟨⟨w,t⟩,hw,rfl⟩ := Finset.mem_image.mp hmem
      exact (mem_cutEdges.mp hw).2.2.2.2.1
    · intro ha
      obtain ⟨ha0,haN⟩ := h.labels a ha
      let w := c-c%a
      obtain ⟨hdiv,hw,hnext⟩ := last_multiple c a ha0
      change a∣w at hdiv
      change w≤c at hw
      change c<w+a at hnext
      have hlow : k<w := by rcases hcut with hcut|hcut <;> omega
      have hu : w+a<k+3*N := by
        rcases hcut with hcut|hcut
        · omega
        · exact endpoint_exception ⟨ha0,haN⟩ (hc a ha) (by omega) hdiv
      have hwa := h.multiples a ha w hlow (by omega) hdiv
      have hwb := h.multiples a ha (w+a) (by omega) hu (Int.dvd_add hdiv (Int.dvd_refl a))
      refine Finset.mem_image.mpr ⟨(w,w+a),mem_cutEdges.mpr ⟨hwa,hwb,hw,hnext,?_,?_⟩,?_⟩
      · simpa using ha
      · simpa using hdiv
      · simp
  calc
    (cutEdges S G c).card = ((cutEdges S G c).image (fun e => e.2-e.1)).card :=
      (Finset.card_image_of_injOn (cut_gap_inj (fun a ha => (h.labels a ha).1))).symm
    _ = S.card := congrArg Finset.card he

theorem cut_partition (G : Finset ℤ) (k N : ℤ) (hN : 0<N) :
    Lcut G k N ∪ Mcut G k N ∪ Rcut G k N=G ∧
    (Lcut G k N).card+(Mcut G k N).card+(Rcut G k N).card=G.card := by
  classical
  have he : Lcut G k N ∪ Mcut G k N ∪ Rcut G k N=G := by
    ext z
    simp only [Lcut,Mcut,Rcut,Finset.mem_union,Finset.mem_filter]
    by_cases hz : z∈G
    · simp [hz]; omega
    · simp [hz]
  have hd₁ : Disjoint (Lcut G k N) (Mcut G k N) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [Lcut,Mcut,Finset.mem_filter] at hz hz'
    omega
  have hd₂ : Disjoint (Lcut G k N ∪ Mcut G k N) (Rcut G k N) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [Lcut,Mcut,Rcut,Finset.mem_union,Finset.mem_filter] at hz hz'
    rcases hz with hz|hz <;> omega
  exact ⟨he,by rw [← Finset.card_union_of_disjoint hd₁,← Finset.card_union_of_disjoint hd₂,he]⟩

/-- Actual-window to extremal-reflection bridge, including the strict
    endpoint exception in the hypothesis rather than losing it. -/
theorem actual_geometry {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N)
    (hc : ∀ a∈S, a<N ∨ ¬ N∣k) :
    Geometry (Lcut G k N) (Mcut G k N) (Rcut G k N)
      (cutEdges S G (k+N)) (cutEdges S G (k+2*N)) := by
  classical
  have hpart := (cut_partition G k N hN).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hw t ht
    simp only [Lcut,Mcut,Finset.mem_filter] at hw ht
    omega
  · intro t ht z hz
    simp only [Mcut,Rcut,Finset.mem_filter] at ht hz
    omega
  · rintro ⟨w,t⟩ he
    obtain ⟨hw,ht,hwc,hct,hs,_⟩ := mem_cutEdges.mp he
    have hn := (h.labels _ hs).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hw,hwc⟩,
      Finset.mem_filter.mpr ⟨ht,hct,by omega⟩⟩
  · rintro ⟨t,z⟩ he
    obtain ⟨ht,hz,htc,hcz,hs,_⟩ := mem_cutEdges.mp he
    have hn := (h.labels _ hs).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ht,by omega,htc⟩,
      Finset.mem_filter.mpr ⟨hz,hcz⟩⟩
  · intro w t he
    obtain ⟨hw,ht,hwc,hct,hs,hd⟩ := mem_cutEdges.mp he
    have hn := h.labels _ hs
    have ht' : t-w∣t := by
      have hh := Int.dvd_add hd (Int.dvd_refl (t-w))
      rwa [show w+(t-w)=t by ring] at hh
    have hupper := endpoint_exception hn (hc _ hs) (show t≤k+2*N by omega) ht'
    have hd' : t-w∣2*t-w := by
      have hh := Int.dvd_add ht' (Int.dvd_refl (t-w))
      rwa [show t+(t-w)=2*t-w by ring] at hh
    rw [hpart]
    exact h.multiples _ hs _ (by omega) (by omega) hd'
  · intro t z he
    obtain ⟨ht,hz,htc,hcz,hs,hd⟩ := mem_cutEdges.mp he
    have hn := h.labels _ hs
    have hd' : z-t∣2*t-z := by
      have hh := Int.dvd_sub hd (Int.dvd_refl (z-t))
      rwa [show t-(z-t)=2*t-z by ring] at hh
    rw [hpart]
    exact h.multiples _ hs _ (by omega) (by omega) hd'
  · intro w t he hr
    obtain ⟨hw,ht,hwc,hct,hs,hd⟩ := mem_cutEdges.mp he
    have hn := h.labels _ hs
    have hr' : 2*t-w∈G ∧ k+2*N<2*t-w := Finset.mem_filter.mp hr
    refine mem_cutEdges.mpr ⟨ht,hr'.1,by omega,hr'.2,?_,?_⟩
    · convert hs using 1; ring
    · have hh := Int.dvd_add hd (Int.dvd_refl (t-w))
      rw [show 2*t-w-t=t-w by ring]
      rwa [show w+(t-w)=t by ring] at hh
  · intro t z he hl
    obtain ⟨ht,hz,htc,hcz,hs,hd⟩ := mem_cutEdges.mp he
    have hn := h.labels _ hs
    have hl' : 2*t-z∈G ∧ 2*t-z≤k+N := Finset.mem_filter.mp hl
    refine mem_cutEdges.mpr ⟨hl'.1,ht,hl'.2,by omega,?_,?_⟩
    · convert hs using 1; ring
    · have hh := Int.dvd_sub hd (Int.dvd_refl (z-t))
      rw [show t-(2*t-z)=z-t by ring]
      rwa [show t-(z-t)=2*t-z by ring] at hh
  · exact cut_gap_inj (fun a ha => (h.labels a ha).1)
  · exact cut_gap_inj (fun a ha => (h.labels a ha).1)

theorem extreme_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.Nonempty) (hR : R.Nonempty) :
    E.card+F.card ≤ (L.card-1)*M.card+M.card*(R.card-1)+M.card+1 := by
  classical
  let ell := L.min' hL
  let rho := R.max' hR
  have hell : ell∈L := Finset.min'_mem _ _
  have hrho : rho∈R := Finset.max'_mem _ _
  have hEsub : E ⊆ (L.erase ell ×ˢ M) ∪ ({ell} ×ˢ row E ell M) := by
    rintro ⟨w,t⟩ he
    obtain ⟨hw,ht⟩ := Finset.mem_product.mp (h.left_sub he)
    by_cases heq : w=ell
    · subst w
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by simp,mem_row.mpr ⟨ht,he⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨heq,hw⟩,ht⟩)
  have hFsub : F ⊆ (M ×ˢ R.erase rho) ∪ (col F rho M ×ˢ {rho}) := by
    rintro ⟨t,z⟩ he
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp (h.right_sub he)
    by_cases heq : z=rho
    · subst z
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨mem_col.mpr ⟨ht,he⟩,by simp⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ht,Finset.mem_erase.mpr ⟨heq,hz⟩⟩)
  have hE := (Finset.card_le_card hEsub).trans (Finset.card_union_le _ _)
  have hF := (Finset.card_le_card hFsub).trans (Finset.card_union_le _ _)
  simp only [Finset.card_product,Finset.card_erase_of_mem hell,Finset.card_singleton,Nat.one_mul] at hE
  simp only [Finset.card_product,Finset.card_erase_of_mem hrho,Finset.card_singleton,Nat.mul_one] at hF
  have hs := midpoint_strips h ell rho hell hrho
    (fun w hw => Finset.min'_le _ _ hw) (fun z hz => Finset.le_max' _ _ hz)
  omega

theorem regular_profiles (l m r : ℕ) (hs : l+m+r≤11)
    (h₁ : 12≤l*m) (h₂ : 12≤m*r)
    (h₃ : 24≤(l-1)*m+m*(r-1)+m+1) :
    (l=2 ∧ m=6 ∧ r=3) ∨ (l=3 ∧ m=4 ∧ r=4) ∨
    (l=3 ∧ m=6 ∧ r=2) ∨ (l=4 ∧ m=4 ∧ r=3) ∨
    (l=3 ∧ m=5 ∧ r=3) := by
  have hm : m≤11 := by omega
  interval_cases m <;> omega

/-- All regular twelve-label deficient integer windows are impossible. -/
theorem regular_twelve_window {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0<N) (hS : S.card=12)
    (hreg : ∀ a∈S,a<N ∨ ¬ N∣k) (hG : G.card≤11) : False := by
  classical
  let L := Lcut G k N
  let M := Mcut G k N
  let R := Rcut G k N
  let E := cutEdges S G (k+N)
  let F := cutEdges S G (k+2*N)
  have hg : Geometry L M R E F := actual_geometry h hN hreg
  have hE : E.card=12 := (cut_card h hN hreg _ (Or.inl rfl)).trans hS
  have hF : F.card=12 := (cut_card h hN hreg _ (Or.inr rfl)).trans hS
  have hsum : L.card+M.card+R.card≤11 := (cut_partition G k N hN).2.le.trans hG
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
  rw [hE,hF] at h₃
  rcases regular_profiles _ _ _ hsum h₁ h₂ h₃ with hp|hp|hp|hp|hp
  · exact asymmetric_twelve_impossible hg hE hF (Or.inl hp)
  · exact asymmetric_twelve_impossible hg hE hF (Or.inr (Or.inl hp))
  · exact asymmetric_twelve_impossible hg hE hF (Or.inr (Or.inr (Or.inl hp)))
  · exact asymmetric_twelve_impossible hg hE hF (Or.inr (Or.inr (Or.inr hp)))
  · exact balanced_twelve_impossible hg hp.1 hp.2.1 hp.2.2 hE hF

#print axioms cut_gap_inj
#print axioms cut_card
#print axioms cut_partition
#print axioms actual_geometry
#print axioms extreme_capacity
#print axioms regular_profiles
#print axioms regular_twelve_window
end Erdos650Twelve

namespace Erdos650Twelve

/-- The actual natural-number statement, with the regularity exception
    explicit. No assumed abstract geometry is left. -/
theorem regular_nat_window_card (S G : Finset ℕ) (k N : ℕ)
    (hS : S.card=12)
    (ha : ∀ a∈S, 1≤a ∧ a≤N)
    (hG : ∀ z∈G, k<z ∧ z<k+3*N)
    (hclosed : ∀ a∈S, ∀ z : ℕ, k<z → z<k+3*N → a∣z → z∈G)
    (hreg : N∉S ∨ ¬ N∣k) :
    12≤G.card := by
  classical
  let cast : ℕ → ℤ := fun a => a
  have hinj : Function.Injective cast := by
    intro a b he
    change (a:ℤ)=(b:ℤ) at he
    exact_mod_cast he
  let T := S.image cast
  let H := G.image cast
  have hT : T.card=12 := (Finset.card_image_of_injective S hinj).trans hS
  have hH : H.card=G.card := Finset.card_image_of_injective G hinj
  have hwin : Window T H (k:ℤ) (N:ℤ) := by
    constructor
    · intro a ha'
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
      have h := ha b hb
      change (0:ℤ)<(b:ℤ) ∧ (b:ℤ)≤N
      exact ⟨by exact_mod_cast (show 0<b by omega),by exact_mod_cast h.2⟩
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
      have h := hG b hb
      change (k:ℤ)<(b:ℤ) ∧ (b:ℤ)<(k:ℤ)+3*(N:ℤ)
      constructor
      · exact_mod_cast h.1
      · exact_mod_cast h.2
    · intro a ha' z hz₁ hz₂ hd
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
      have hz0 : 0≤z := by omega
      let t := z.toNat
      have ht : (t:ℤ)=z := Int.toNat_of_nonneg hz0
      have hk : k<t := by exact_mod_cast (show (k:ℤ)<(t:ℤ) by omega)
      have hu : t<k+3*N := by exact_mod_cast (show (t:ℤ)<(k:ℤ)+3*(N:ℤ) by omega)
      have hdt : b∣t := Int.natCast_dvd_natCast.mp (by
        rw [ht]
        exact hd)
      exact Finset.mem_image.mpr ⟨t,hclosed b hb t hk hu hdt,ht⟩
  have hN : (0:ℤ)<N := by
    obtain ⟨a,haa⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    have := ha a haa
    exact_mod_cast (show 0<N by omega)
  have hregular : ∀ a∈T,a<(N:ℤ) ∨ ¬ (N:ℤ)∣(k:ℤ) := by
    intro a hmem
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hmem
    rcases hreg with h|h
    · left
      have hlt : b<N := by
        have := (ha b hb).2
        have hne : b≠N := fun he => h (he ▸ hb)
        omega
      change (b:ℤ)<(N:ℤ)
      exact_mod_cast hlt
    · right
      intro hd
      exact h (Int.natCast_dvd_natCast.mp hd)
  by_contra! hh
  exact regular_twelve_window hwin hN hT hregular (by omega)

#print axioms regular_nat_window_card
end Erdos650Twelve
