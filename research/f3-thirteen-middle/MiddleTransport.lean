import AllWindows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Erdos650Middle
open Erdos650Twelve Finset
open scoped BigOperators

/-- The only way a strict-cut right slot skips the nearest multiple. -/
theorem right_skip {a c N : ℤ} (ha : 0<a) (h : a < (slot c N a).2) :
    (slot c N a).2=2*a ∧ 2*a<N ∧ c%a=0 ∧ c%(3*a)≠a := by
  by_cases hz : c%a=0
  · unfold slot at h ⊢
    rw [if_pos hz] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega
  · unfold slot at h
    rw [if_neg hz] at h
    have h0 := Int.emod_nonneg c (by omega : a≠0)
    simp only [Prod.snd] at h
    omega

theorem left_skip {a c N : ℤ} (ha : 0<a) (h : a < (slot c N a).1) :
    (slot c N a).1=2*a ∧ 2*a<N ∧ c%a=0 ∧ c%(3*a)=a := by
  by_cases hz : c%a=0
  · unfold slot at h ⊢
    rw [if_pos hz] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> omega
  · unfold slot at h
    rw [if_neg hz] at h
    have h0 := Int.emod_lt_of_pos c ha
    simp only [Prod.fst] at h
    omega

/-- The strict cut's exceptional orientation prevents backward movement
even at N=3a. No generic arbitrary slot choice has this property. -/
theorem middle_monotone {a c N : ℤ} (ha : 0<a ∧ a<N) :
    (slot c N a).2 + (slot (c+N) N a).1 ≤ N := by
  obtain ⟨_,_,hr⟩ := slot_valid (c:=c) ha
  obtain ⟨_,hl,_⟩ := slot_valid (c:=c+N) ha
  have hd : a∣(slot c N a).2+(slot (c+N) N a).1-N := by
    convert Int.dvd_sub hr hl using 1 <;> ring
  by_contra! hbad
  have hgap := Int.le_of_dvd (by omega : 0<(slot c N a).2+(slot (c+N) N a).1-N) hd
  by_cases hR : a<(slot c N a).2
  · obtain ⟨hr',hsmall,hz,hmod⟩ := right_skip ha.1 hR
    by_cases hL : a<(slot (c+N) N a).1
    · obtain ⟨hl',_,hz',hmod'⟩ := left_skip ha.1 hL
      have hc : a∣c := ⟨c/a,by have h := Int.emod_add_mul_ediv c a; omega⟩
      have hc' : a∣c+N := ⟨(c+N)/a,by have h := Int.emod_add_mul_ediv (c+N) a; omega⟩
      have hN : a∣N := by
        convert Int.dvd_sub hc' hc using 1 <;> ring
      have hthird := Int.le_of_dvd (by omega : 0<N-2*a)
        (Int.dvd_sub hN (Int.dvd_mul_left 2 a))
      have he : N=3*a := by omega
      have hm : (c+N)%(3*a)=c%(3*a) := by
        rw [he,Int.add_emod]
        simp
      exact hmod (hm.symm.trans hmod')
    · omega
  · by_cases hL : a<(slot (c+N) N a).1
    · obtain ⟨hl',hsmall,_,_⟩ := left_skip ha.1 hL
      omega
    · omega

def pairAt (c N a : ℤ) : ℤ × ℤ :=
  (c-(slot c N a).1,c+(slot c N a).2)

theorem pairAt_inj {c N a b : ℤ} (ha : 0<a ∧ a<N) (hb : 0<b ∧ b<N)
    (he : pairAt c N a=pairAt c N b) : a=b := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp [pairAt] at h1 h2
  exact slot_injective (c:=c) ha hb (Prod.ext (by omega) (by omega))

theorem pairAt_mem {S G : Finset ℤ} {k N c a : ℤ} (h : Window S G k N)
    (hc : k+N≤c ∧ c≤k+2*N) (ha : a∈S.erase N) :
    pairAt c N a∈beforeCut G c N ×ˢ afterCut G c N := by
  obtain ⟨hne,haS⟩ := Finset.mem_erase.mp ha
  have ha' := h.labels a haS
  obtain ⟨hs,hd,he⟩ := slot_valid (c:=c) (by omega : 0<a ∧ a<N)
  have hm := h.multiples a haS
  unfold pairAt
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hm _ (by omega) (by omega) hd,by omega,by omega⟩,
     Finset.mem_filter.mpr ⟨hm _ (by omega) (by omega) he,by omega,by omega⟩⟩

/-- When the injection's cardinal bound is tight, the entire product
is used, not merely a large subset of it. -/
theorem pairAt_saturated {S G : Finset ℤ} {k N c : ℤ} (h : Window S G k N)
    (hc : k+N≤c ∧ c≤k+2*N)
    (hs : (S.erase N).card=(beforeCut G c N).card*(afterCut G c N).card) :
    (S.erase N).image (pairAt c N)=beforeCut G c N ×ˢ afterCut G c N := by
  classical
  have hsub : (S.erase N).image (pairAt c N)⊆beforeCut G c N ×ˢ afterCut G c N := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact pairAt_mem h hc ha
  have hi : Set.InjOn (pairAt c N) (↑(S.erase N) : Set ℤ) := by
    intro a ha b hb he
    have ha' := h.labels a (Finset.mem_of_mem_erase ha)
    have hb' := h.labels b (Finset.mem_of_mem_erase hb)
    have hna := (Finset.mem_erase.mp ha).1
    have hnb := (Finset.mem_erase.mp hb).1
    exact pairAt_inj (by omega) (by omega) he
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injOn hi,Finset.card_product,hs]

theorem sum_middle_left (L M : Finset ℤ) :
    (∑ p∈L ×ˢ M,p.2)=(L.card:ℤ)*(∑ y∈M,y) := by
  rw [Finset.sum_product]
  simp [nsmul_eq_mul]

theorem sum_middle_right (M R : Finset ℤ) :
    (∑ p∈M ×ˢ R,p.1)=(R.card:ℤ)*(∑ y∈M,y) := by
  rw [Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp [nsmul_eq_mul]

/-- Equal middle multiplicities plus chronological monotonicity gives
pointwise preservation of the actual middle mark. -/
theorem monotone_sum_rigid {T : Finset ℤ} {f g : ℤ → ℤ}
    (h : ∀ a∈T,f a≤g a) (he : (∑ a∈T,f a)=(∑ a∈T,g a)) :
    ∀ a∈T,f a=g a := by
  intro a ha
  have hf := Finset.sum_erase_add (s:=T) f ha
  have hg := Finset.sum_erase_add (s:=T) g ha
  have hl : (∑ b∈T.erase a,f b)≤∑ b∈T.erase a,g b :=
    Finset.sum_le_sum (fun b hb => h b (Finset.mem_of_mem_erase hb))
  have hle := h a ha
  omega

theorem same_middle_of_saturation {T L M R : Finset ℤ} {c N : ℤ}
    (ht : ∀ a∈T,0<a ∧ a<N)
    (hL : T.image (pairAt c N)=L ×ˢ M)
    (hR : T.image (pairAt (c+N) N)=M ×ˢ R)
    (hc : L.card=R.card) :
    ∀ a∈T,(pairAt c N a).2=(pairAt (c+N) N a).1 := by
  classical
  have hi₁ : Set.InjOn (pairAt c N) (↑T : Set ℤ) :=
    fun _ ha _ hb he => pairAt_inj (ht _ ha) (ht _ hb) he
  have hi₂ : Set.InjOn (pairAt (c+N) N) (↑T : Set ℤ) :=
    fun _ ha _ hb he => pairAt_inj (ht _ ha) (ht _ hb) he
  have he₁ : (∑ a∈T,(pairAt c N a).2)=(L.card:ℤ)*(∑ y∈M,y) := by
    calc
      _ = ∑ p∈T.image (pairAt c N),p.2 := (Finset.sum_image hi₁).symm
      _ = _ := by rw [hL,sum_middle_left]
  have he₂ : (∑ a∈T,(pairAt (c+N) N a).1)=(R.card:ℤ)*(∑ y∈M,y) := by
    calc
      _ = ∑ p∈T.image (pairAt (c+N) N),p.1 := (Finset.sum_image hi₂).symm
      _ = _ := by rw [hR,sum_middle_right]
  apply monotone_sum_rigid
  · intro a ha
    have hm := middle_monotone (c:=c) (ht a ha)
    change c+(slot c N a).2≤c+N-(slot (c+N) N a).1
    omega
  · rw [he₁,he₂,hc]

/-- Integer profile collapse for an aligned thirteen-label obstruction.
u,v,w are OPEN strip sizes after removing the two anchors. -/
theorem aligned_profile (u v w : ℕ)
    (hs : u+v+w≤10) (h₁ : 12≤u*v) (h₂ : 12≤v*w) :
    (u=2 ∧ v=6 ∧ w=2) ∨ (u=3 ∧ v=4 ∧ w=3) := by
  have hv : v≤10 := by omega
  interval_cases v <;> omega

/-- The actual aligned window must saturate both cut products and
preserve every label's middle mark. This is stronger than a profile count. -/
theorem aligned_thirteen_transport {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hs : S.card=13) (hg : G.card≤12)
    (hmem : N∈S) (hd : N∣k) :
    let L := beforeCut G (k+N) N
    let M := afterCut G (k+N) N
    let R := afterCut G (k+2*N) N
    ((L.card=2 ∧ M.card=6 ∧ R.card=2) ∨
      (L.card=3 ∧ M.card=4 ∧ R.card=3)) ∧
    (S.erase N).image (pairAt (k+N) N)=L ×ˢ M ∧
    (S.erase N).image (pairAt (k+2*N) N)=M ×ˢ R ∧
    ∀ a∈S.erase N,(pairAt (k+N) N a).2=(pairAt (k+2*N) N a).1 := by
  classical
  let L := beforeCut G (k+N) N
  let M := afterCut G (k+N) N
  let R := afterCut G (k+2*N) N
  have hN : 0<N := (h.labels N hmem).1
  have hp : k+N∈Lcut G k N := Finset.mem_filter.mpr
    ⟨h.multiples N hmem _ (by omega) (by omega) (Int.dvd_add hd (dvd_refl _)),le_rfl⟩
  have hq : k+2*N∈Mcut G k N := Finset.mem_filter.mpr
    ⟨h.multiples N hmem _ (by omega) (by omega) (Int.dvd_add hd (Int.dvd_mul_left 2 N)),
     by omega,le_rfl⟩
  have hl : L=(Lcut G k N).erase (k+N) := by
    ext z
    simp only [L,beforeCut,Lcut,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨by omega,hz,by omega⟩
    · rintro ⟨hne,hz,hz'⟩
      have := h.interior z hz
      exact ⟨hz,by omega⟩
  have hm : M=(Mcut G k N).erase (k+2*N) := by
    ext z
    simp only [M,afterCut,Mcut,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨by omega,hz,by omega⟩
    · rintro ⟨hne,hz,hz'⟩
      exact ⟨hz,by omega⟩
  have hm' : beforeCut G (k+2*N) N=M := by
    ext z
    simp only [M,beforeCut,afterCut,Finset.mem_filter]
    exact and_congr_right fun _ => by omega
  have hr : R=Rcut G k N := by
    ext z
    simp only [R,afterCut,Rcut,Finset.mem_filter]
    exact and_congr_right fun hz => by have := h.interior z hz; omega
  have hT : (S.erase N).card=12 := by rw [Finset.card_erase_of_mem hmem,hs]
  have hsum := (cut_partition G k N hN).2
  have hsum' : L.card+M.card+R.card≤10 := by
    rw [hl,hm,hr,Finset.card_erase_of_mem hp,Finset.card_erase_of_mem hq]
    have hLp := Finset.card_pos.mpr ⟨_,hp⟩
    have hMp := Finset.card_pos.mpr ⟨_,hq⟩
    omega
  have h₁ := strict_cut h (k+N) (by omega)
  have h₂ := strict_cut h (k+2*N) (by omega)
  rw [hT] at h₁ h₂
  change 12≤L.card*M.card at h₁
  rw [hm'] at h₂
  change 12≤M.card*R.card at h₂
  have hprof := aligned_profile _ _ _ hsum' h₁ h₂
  have hLR : L.card=R.card := by rcases hprof with h'|h' <;> omega
  have hLM : (S.erase N).card=L.card*M.card := by
    rcases hprof with ⟨hL,hM,hR⟩|⟨hL,hM,hR⟩ <;> rw [hT,hL,hM] <;> decide
  have hMR : (S.erase N).card=M.card*R.card := by
    rcases hprof with ⟨hL,hM,hR⟩|⟨hL,hM,hR⟩ <;> rw [hT,hM,hR] <;> decide
  have hsat₁ := pairAt_saturated h (c:=k+N) (by omega) hLM
  have hsat₂ := pairAt_saturated h (c:=k+2*N) (by omega)
    (by rw [hm']; exact hMR)
  change (S.erase N).image (pairAt (k+N) N)=L ×ˢ M at hsat₁
  rw [hm'] at hsat₂
  change (S.erase N).image (pairAt (k+2*N) N)=M ×ˢ R at hsat₂
  have hshift : k+N+N=k+2*N := by ring
  have ht : ∀ a∈S.erase N,0<a ∧ a<N := by
    intro a ha
    have ha' := h.labels a (Finset.mem_of_mem_erase ha)
    have hn := (Finset.mem_erase.mp ha).1
    omega
  have he := same_middle_of_saturation ht hsat₁ (by rw [hshift]; exact hsat₂) hLR
  rw [hshift] at he
  exact ⟨hprof,hsat₁,hsat₂,he⟩

/-- Two points in an open full-width strip force all strictly short
labels to use its unique pair. This pays one exceptional row, not two. -/
theorem at_most_one_short {S G : Finset ℤ} {k N : ℤ} (h : Window S G k N)
    (hcard : (beforeCut G (k+N) N).card=2) :
    (S.filter fun a => 2*a<N).card≤1 := by
  classical
  let c := k+N
  let L := beforeCut G c N
  have two (a : ℤ) (ha : a∈S) (hs : 2*a<N) :
      ∃ z : ℤ, z-a∈L ∧ z∈L := by
    have ha' := h.labels a ha
    let z := c-1-(c-1)%a
    have h0 := Int.emod_nonneg (c-1) (by omega : a≠0)
    have h1 := Int.emod_lt_of_pos (c-1) ha'.1
    have hd : a∣z := ⟨(c-1)/a,by dsimp [z]; have hh := Int.emod_add_mul_ediv (c-1) a; omega⟩
    have hz : c-a≤z ∧ z<c := by dsimp [z]; omega
    have hd' : a∣z-a := Int.dvd_sub hd (dvd_refl _)
    have hc : c=k+N := rfl
    have hz' := h.multiples a ha z (by omega) (by omega) hd
    have hw := h.multiples a ha (z-a) (by omega) (by omega) hd'
    exact ⟨z,Finset.mem_filter.mpr ⟨hw,by omega,by omega⟩,
      Finset.mem_filter.mpr ⟨hz',by omega,by omega⟩⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haS,ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS,hb'⟩ := Finset.mem_filter.mp hb
  obtain ⟨z,hz,hz'⟩ := two a haS ha'
  obtain ⟨w,hw,hw'⟩ := two b hbS hb'
  have ha0 := (h.labels a haS).1
  have hb0 := (h.labels b hbS).1
  have hza : ({z-a,z}:Finset ℤ)⊆L := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hwb : ({w-b,w}:Finset ℤ)⊆L := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hL : L.card=2 := hcard
  have hzL := Finset.eq_of_subset_of_card_le hza (by rw [hL,Finset.card_pair (by omega : z-a≠z)])
  have hwL := Finset.eq_of_subset_of_card_le hwb (by rw [hL,Finset.card_pair (by omega : w-b≠w)])
  rw [← hwL] at hz hz'
  rw [← hzL] at hw hw'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz hz' hw hw'
  omega

/-- A genuine arithmetic boundary: using arbitrary strict slots instead
of the residue-tested orientation would permit reverse middle transport. -/
theorem orientation_control :
    slot 6 6 2=(2,4) ∧ slot 12 6 2=(2,4) ∧
      (slot 6 6 2).2+(slot 12 6 2).1=6 ∧ (4:ℤ)+4>6 := by decide

#print axioms right_skip
#print axioms left_skip
#print axioms middle_monotone
#print axioms pairAt_inj
#print axioms pairAt_mem
#print axioms pairAt_saturated
#print axioms sum_middle_left
#print axioms sum_middle_right
#print axioms monotone_sum_rigid
#print axioms same_middle_of_saturation
#print axioms aligned_profile
#print axioms aligned_thirteen_transport
#print axioms at_most_one_short
#print axioms orientation_control
end Erdos650Middle
