import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.ByContra

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650InverseWindow

/-- First multiple weakly to the right of a cut. Equality is allowed:
the open interval does not contain the cut itself. -/
def nextHit (c a : ℤ) : ℤ :=
  if c % a = 0 then c else c - c % a + a

theorem nextHit_spec {c a : ℤ} (ha : 0 < a) :
    a ∣ nextHit c a ∧ c ≤ nextHit c a ∧ nextHit c a < c+a := by
  have h0 := Int.emod_nonneg c (by omega : a≠0)
  have h1 := Int.emod_lt_of_pos c ha
  have hd : a ∣ c-c%a := ⟨c/a,by have h := Int.emod_add_mul_ediv c a; omega⟩
  unfold nextHit
  by_cases hz : c%a=0
  · rw [if_pos hz]
    rw [hz,sub_zero] at hd
    exact ⟨hd,le_rfl,by omega⟩
  · rw [if_neg hz]
    exact ⟨Int.dvd_add hd (dvd_refl a),by omega,by omega⟩

theorem no_multiple_before_nextHit {c a z : ℤ} (ha : 0<a)
    (hz : c≤z) (hnext : z<nextHit c a) : ¬ a∣z := by
  intro hd
  obtain ⟨hdiv,_,hhi⟩ := nextHit_spec (c:=c) ha
  have hsub := Int.dvd_sub hdiv hd
  have hle := Int.le_of_dvd (by omega : 0<nextHit c a-z) hsub
  omega

/-- Every nonempty positive label family admits a rightward slide to
an endpoint hit without introducing any new interior multiple.
This is a global existence reduction, not a profile-preserving claim. -/
theorem slide_to_right_hit (S : Finset ℤ) (hS : S.Nonempty)
    (hpos : ∀ a∈S,0<a) (k N : ℤ) :
    ∃ k'≥k, (∃ a∈S,a∣k'+3*N) ∧
      ∀ a∈S,∀ z : ℤ,k'<z → z<k'+3*N → a∣z → k<z ∧ z<k+3*N := by
  let T := S.image (nextHit (k+3*N))
  have hT : T.Nonempty := by
    obtain ⟨a,ha⟩ := hS
    exact ⟨_,Finset.mem_image_of_mem _ ha⟩
  let t := T.min' hT
  have ht : t∈T := Finset.min'_mem _ _
  obtain ⟨b,hb,hbt⟩ := Finset.mem_image.mp ht
  have htlo : k+3*N≤t := by
    rw [←hbt]
    exact (nextHit_spec (hpos b hb)).2.1
  refine ⟨t-3*N,by omega,?_,?_⟩
  · refine ⟨b,hb,?_⟩
    rw [show t-3*N+3*N=t by omega,←hbt]
    exact (nextHit_spec (hpos b hb)).1
  · intro a ha z hz hhi hdiv
    have hta : t≤nextHit (k+3*N) a :=
      T.min'_le _ (Finset.mem_image_of_mem _ ha)
    refine ⟨by omega,?_⟩
    by_contra! hbad
    exact no_multiple_before_nextHit (hpos a ha) hbad (by omega) hdiv

/-- The inverse-window criterion. If u and v are the first and last
a-multiples in the inclusive mark span [lo,hi] and that whole internal
menu is covered, then the open interval (x,y) containing the span
has no additional a-multiples exactly when the nearest excluded
predecessor/successor stay outside. -/
theorem menu_iff_endpoints {G : Finset ℤ} {a lo hi u v x y : ℤ}
    (ha : 0<a) (hlu : lo≤u) (huv : u≤v) (hvh : v≤hi)
    (hpred : u-a<lo) (hsucc : hi<v+a)
    (hdu : a∣u) (hdv : a∣v) (hx : x<lo) (hy : hi<y)
    (hG : ∀ z∈G,lo≤z ∧ z≤hi)
    (hcover : ∀ z,u≤z → z≤v → a∣z → z∈G) :
    (∀ z,x<z → z<y → a∣z → z∈G) ↔ u-a≤x ∧ y≤v+a := by
  constructor
  · intro h
    constructor
    · by_contra! hbad
      have hm := h (u-a) hbad (by omega) (Int.dvd_sub hdu (dvd_refl a))
      have hh := (hG _ hm).1
      omega
    · by_contra! hbad
      have hm := h (v+a) (by omega) hbad (Int.dvd_add hdv (dvd_refl a))
      have hh := (hG _ hm).2
      omega
  · rintro ⟨hl,hr⟩ z hzl hzh hd
    have hzu : u≤z := by
      by_contra! hbad
      have hle := Int.le_of_dvd (by omega : 0<u-z) (Int.dvd_sub hdu hd)
      omega
    have hzv : z≤v := by
      by_contra! hbad
      have hle := Int.le_of_dvd (by omega : 0<z-v) (Int.dvd_sub hd hdv)
      omega
    exact hcover z hzu hzv hd

/-- Compress a window about a fixed inclusive span. The least length
needed is hi-lo+2 for integral endpoints with strict containment.
No new interior points are introduced by the compression. -/
theorem compress_span {x lo hi N M : ℤ}
    (hlo : x<lo) (hspan : lo≤hi) (hhi : hi<x+3*N)
    (hMN : M≤N) (hlen : hi-lo+2≤3*M) :
    ∃ y, x≤y ∧ y<lo ∧ hi<y+3*M ∧ y+3*M≤x+3*N := by
  let y := max x (hi+1-3*M)
  have hyx : x≤y := le_max_left _ _
  have hyy : hi+1-3*M≤y := le_max_right _ _
  have hylo : y≤lo-1 := max_le (by omega) (by omega)
  have hyr : y≤x+3*N-3*M := max_le (by omega) (by omega)
  exact ⟨y,hyx,by omega,by omega,by omega⟩

/-- A pair of commensurate labels imposes a bounded integer phase
difference at a cut. This is the exact arithmetic constraint, not
an extra assumption on an abstract real geometry. -/
theorem commensurate_phase {a b d p q u v c : ℤ}
    (hd : 0<d) (ha : a=p*d) (hb : b=q*d)
    (hau : a∣u) (hbv : b∣v)
    (hu : c-a<u ∧ u≤c) (hv : c-b<v ∧ v≤c) :
    ∃ j : ℤ, -p<j ∧ j<q ∧ u-v=d*j := by
  have hda : d∣a := ⟨p,by rw [ha,mul_comm]⟩
  have hdb : d∣b := ⟨q,by rw [hb,mul_comm]⟩
  obtain ⟨j,hj⟩ := Int.dvd_sub (hda.trans hau) (hdb.trans hbv)
  have hlt : -p<j := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hd.le
    have hneg : d*(-p)= -a := by rw [ha,mul_neg, mul_comm d p]
    rw [hneg,←hj] at hm
    omega
  have hgt : j<q := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hd.le
    have he : d*q=b := by rw [hb,mul_comm]
    rw [he,←hj] at hm
    omega
  exact ⟨j,hlt,hgt,hj⟩

/-- Every point of an open window with length 3N belongs to a
consecutive triple of its own multiples when its step is below N. -/
theorem triple_through_mark {k N a z : ℤ}
    (ha : 0<a ∧ a<N) (hz : k<z ∧ z<k+3*N) :
    (k<z-a ∧ z+a<k+3*N) ∨
    (k<z+a ∧ z+2*a<k+3*N) ∨
    (k<z-2*a ∧ z-a<k+3*N) := by
  by_cases hl : k<z-a
  · by_cases hr : z+a<k+3*N
    · exact Or.inl ⟨hl,hr⟩
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)

/-- A new mark of a minimal Hall obstruction must complete an arithmetic
progression with two retained marks. The explicit two-owner premise
comes from the minimal-Hall dual, and at least one owner is below N.
All positions and the scale are arbitrary integers. -/
theorem one_mark_AP_completion {S G H : Finset ℤ} {k N z : ℤ}
    (hlabels : ∀ a∈S,0<a ∧ a≤N)
    (hG : ∀ w∈G,k<w ∧ w<k+3*N)
    (hcover : ∀ a∈S,∀ w,k<w → w<k+3*N → a∣w → w∈G)
    (hret : G.erase z⊆H) (hz : z∈G)
    (howners : ∃ a∈S,∃ b∈S,a≠b ∧ a∣z ∧ b∣z) :
    ∃ u∈H,∃ v∈H,u<v ∧
      (((v-u)∣u ∧ (z=2*u-v ∨ z=2*v-u)) ∨
       (∃ a : ℤ,0<a ∧ v-u=2*a ∧ a∣u ∧ z=u+a)) := by
  obtain ⟨a,ha,b,hb,hab,haz,hbz⟩ := howners
  obtain ⟨c,hc,hcl,hcz⟩ : ∃ c∈S,c<N ∧ c∣z := by
    by_cases haN : a<N
    · exact ⟨a,ha,haN,haz⟩
    · have ha' := (hlabels a ha).2
      have hb' := (hlabels b hb).2
      exact ⟨b,hb,by omega,hbz⟩
  have hc0 := (hlabels c hc).1
  have hz' := hG z hz
  have htwo : c∣2*c := dvd_mul_left _ _
  have old (w : ℤ) (hl : k<w) (hr : w<k+3*N) (hne : w≠z)
      (hd : c∣w) : w∈H :=
    hret (Finset.mem_erase.mpr ⟨hne,hcover c hc w hl hr hd⟩)
  rcases triple_through_mark ⟨hc0,hcl⟩ hz' with ⟨hl,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have hdu := Int.dvd_sub hcz (dvd_refl c)
    have hdv := Int.dvd_add hcz (dvd_refl c)
    refine ⟨z-c,old _ hl (by omega) (by omega) hdu,
      z+c,old _ (by omega) hr (by omega) hdv,by omega,?_⟩
    exact Or.inr ⟨c,hc0,by omega,hdu,by omega⟩
  · have hdu := Int.dvd_add hcz (dvd_refl c)
    have hdv := Int.dvd_add hcz htwo
    refine ⟨z+c,old _ hl (by omega) (by omega) hdu,
      z+2*c,old _ (by omega) hr (by omega) hdv,by omega,Or.inl ⟨?_,Or.inl (by omega)⟩⟩
    rw [show z+2*c-(z+c)=c by omega]
    exact hdu
  · have hdu := Int.dvd_sub hcz htwo
    have hdv := Int.dvd_sub hcz (dvd_refl c)
    refine ⟨z-2*c,old _ hl (by omega) (by omega) hdu,
      z-c,old _ (by omega) hr (by omega) hdv,by omega,Or.inl ⟨?_,Or.inr (by omega)⟩⟩
    rw [show z-c-(z-2*c)=c by omega]
    exact hdu

#print axioms triple_through_mark
#print axioms one_mark_AP_completion
#print axioms nextHit_spec
#print axioms no_multiple_before_nextHit
#print axioms slide_to_right_hit
#print axioms menu_iff_endpoints
#print axioms compress_span
#print axioms commensurate_phase

end Erdos650InverseWindow
