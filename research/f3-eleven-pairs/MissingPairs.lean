import Mathlib
import F3TenEndpoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650ElevenPairs
open Finset

/-- All selected pairs from any subset of {1,...,N} are universally legal. -/
def UniversalLegal (N u v : ℤ) : Prop :=
  ∃ a : ℤ, 0<a ∧ a≤N ∧ a∣u ∧
    (v-u=a ∨ (v-u=2*a ∧ N<2*a))

/-- Cancel the common positive step. The two legal gap regimes retain
their respective divisibility restrictions on the starting index. -/
theorem legal_step {N a t k : ℤ} (ha : 0<a)
    (h : UniversalLegal N (a*t) (a*(t+k))) :
    (k*a≤N ∧ k∣t) ∨ (N<k*a ∧ k*a≤2*N ∧ k∣2*t) := by
  obtain ⟨d,hd,hdN,hdvd,hgap⟩ := h
  have he : a*(t+k)-a*t=k*a := by ring
  rw [he] at hgap
  obtain ⟨w,hw⟩ := hdvd
  rcases hgap with hgap | ⟨hgap,hbig⟩
  · left
    refine ⟨by omega, w, ?_⟩
    have hm : a*t=a*(k*w) := by
      calc
        a*t=d*w := hw
        _=(k*a)*w := by rw [hgap]
        _=a*(k*w) := by ring
    exact Int.eq_of_mul_eq_mul_left (by omega : a≠0) hm
  · right
    refine ⟨by omega,by omega,w,?_⟩
    have hm : a*(2*t)=a*(k*w) := by
      calc
        a*(2*t)=2*(a*t) := by ring
        _=2*(d*w) := by rw [hw]
        _=(2*d)*w := by ring
        _=(k*a)*w := by rw [hgap]
        _=a*(k*w) := by ring
    exact Int.eq_of_mul_eq_mul_left (by omega : a≠0) hm

theorem gap_two_missing {N a t : ℤ} (ha : 0<a) (hs : 2*a<N)
    (ht : t%2≠0) : ¬UniversalLegal N (a*t) (a*(t+2)) := by
  intro h
  rcases legal_step ha h with ⟨_,w,hw⟩ | ⟨hbig,_,_⟩ <;> omega

theorem gap_three_missing {N a t : ℤ} (ha : 0<a) (ht : t%3≠0) :
    ¬UniversalLegal N (a*t) (a*(t+3)) := by
  intro h
  rcases legal_step ha h with ⟨_,w,hw⟩ | ⟨_,_,w,hw⟩ <;> omega

theorem gap_four_missing {N a t : ℤ} (ha : 0<a) (ht : t%2≠0) :
    ¬UniversalLegal N (a*t) (a*(t+4)) := by
  intro h
  rcases legal_step ha h with ⟨_,w,hw⟩ | ⟨_,_,w,hw⟩ <;> omega

theorem gap_five_missing {N a t : ℤ} (ha : 0<a)
    (ht : t%5≠0 ∨ 2*N<5*a) :
    ¬UniversalLegal N (a*t) (a*(t+5)) := by
  intro h
  have hh := legal_step ha h
  rcases ht with ht | ht
  · rcases hh with ⟨_,w,hw⟩ | ⟨_,_,w,hw⟩ <;> omega
  · rcases hh with ⟨hlo,_⟩ | ⟨_,hhi,_⟩ <;> omega

/-- Five misses, distributed across three distinct gap lengths. -/
def baseMissing (q : ℤ) : Finset (ℕ × ℕ) :=
  ((Finset.range 6) ×ˢ (Finset.range 6)).filter (fun z =>
    (z.2=z.1+2 ∧ (q+(z.1:ℤ))%2≠0) ∨
    (z.2=z.1+3 ∧ (q+(z.1:ℤ))%3≠0) ∨
    (z.2=z.1+4 ∧ (q+(z.1:ℤ))%2≠0))

theorem baseMissing_periodic (q : ℤ) : baseMissing q=baseMissing (q%6) := by
  ext z
  simp only [baseMissing,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

theorem baseMissing_card (q : ℤ) : (baseMissing q).card=5 := by
  have h0 : 0≤q%6 := Int.emod_nonneg q (by decide)
  have h1 : q%6<6 := Int.emod_lt_of_pos q (by decide)
  have htable : ∀ r : Fin 6, (baseMissing (r.val:ℤ)).card=5 := by decide
  have hr : ((q%6).toNat:ℤ)=q%6 := Int.toNat_of_nonneg h0
  rw [baseMissing_periodic]
  simpa only [hr] using htable ⟨(q%6).toNat,by omega⟩

def sixIndices (q : ℤ) (t : ℕ) : Finset (ℕ × ℕ) :=
  insert (t,t+5) (baseMissing q)

theorem sixIndices_card (q : ℤ) (t : ℕ) : (sixIndices q t).card=6 := by
  have hn : (t,t+5)∉baseMissing q := by
    simp only [baseMissing,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    omega
  rw [sixIndices,Finset.card_insert_of_notMem hn,baseMissing_card]

/-- A small actual divisor forces six absent unordered pairs in the
same neighborhood. Both regimes include their genuine interval bounds. -/
theorem six_missing_pairs (S : Finset ℤ) (N x a : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (ha : a∈S) (hsmall : 2*a<N) :
    ∃ F : Finset (ℤ × ℤ), F.card=6 ∧
      (∀ z∈F, z.1∈Erdos650TenEndpoint.neighbors N x S ∧
        z.2∈Erdos650TenEndpoint.neighbors N x S ∧ z.1<z.2 ∧
        ¬UniversalLegal N z.1 z.2) := by
  classical
  have hap := (hS a ha).1
  let q : ℤ := x/a+1
  let t : ℕ := if 3*N≤7*a then 0 else if q%5=0 then 1 else 0
  let B := sixIndices q t
  let f (z : ℕ × ℕ) : ℤ × ℤ :=
    (a*(q+(z.1:ℤ)),a*(q+(z.2:ℤ)))
  have hc : x<a*q ∧ a*q≤x+a := by
    simpa only [Erdos650TenEndpoint.first,q] using Erdos650TenEndpoint.first_bounds x a hap
  have ht : t≤1 := by
    dsimp [t]
    split
    · decide
    · split <;> decide
  have ht1 : t=1 → 7*a<3*N := by
    intro hh
    dsimp [t] at hh
    split at hh <;> omega
  have hinj : Function.Injective f := by
    intro z w he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    have h1' := Int.eq_of_mul_eq_mul_left (by omega : a≠0) h1
    have h2' := Int.eq_of_mul_eq_mul_left (by omega : a≠0) h2
    apply Prod.ext <;> omega
  have hidx : ∀ z∈B, z.1<z.2 ∧ z.2≤6 ∧ (z.2=6 → 7*a<3*N) := by
    intro z hz
    change z∈insert (t,t+5) (baseMissing q) at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨by omega,by omega,fun hh => ht1 (by omega)⟩
    · have hh := Finset.mem_filter.mp hz
      have hbounds := Finset.mem_product.mp hh.1
      have hi := Finset.mem_range.mp hbounds.1
      have hj := Finset.mem_range.mp hbounds.2
      rcases hh.2 with h | h | h <;> exact ⟨by omega,by omega,by omega⟩
  have hcoord (i : ℕ) (hi : i≤6) (hi6 : i=6 → 7*a<3*N) :
      a*(q+(i:ℤ))∈Erdos650TenEndpoint.neighbors N x S := by
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := by exact_mod_cast Nat.zero_le i
    have hmul0 := mul_nonneg (le_of_lt hap) hi0
    have hlo : x<a*(q+(i:ℤ)) := by nlinarith [hc.1]
    have hhi : a*(q+(i:ℤ))<x+3*N := by
      by_cases hi5 : i≤5
      · have hiz : (i:ℤ)≤5 := by exact_mod_cast hi5
        have hmul := mul_le_mul_of_nonneg_left hiz (le_of_lt hap)
        nlinarith [hc.2]
      · have hei : i=6 := by omega
        have hseven := hi6 hei
        subst i
        norm_num at *
        nlinarith [hc.2]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hlo,hhi⟩,a,ha,⟨q+(i:ℤ),rfl⟩⟩
  have hnot : ∀ z∈B, ¬UniversalLegal N (f z).1 (f z).2 := by
    intro z hz
    change z∈insert (t,t+5) (baseMissing q) at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have hbad : (q+(t:ℤ))%5≠0 ∨ 2*N<5*a := by
        by_cases hshort : 3*N≤7*a
        · right; omega
        · left
          by_cases hq : q%5=0
          · have he : t=1 := by simp [t,hshort,hq]
            rw [he]
            norm_num
            omega
          · have he : t=0 := by simp [t,hshort,hq]
            simpa [he] using hq
      have hh := gap_five_missing (N:=N) hap hbad
      simpa only [f,Nat.cast_add,Nat.cast_ofNat,add_assoc] using hh
    · have hh := (Finset.mem_filter.mp hz).2
      rcases hh with ⟨hgap,hmod⟩ | ⟨hgap,hmod⟩ | ⟨hgap,hmod⟩
      · have hm := gap_two_missing (N:=N) hap hsmall hmod
        simpa only [f,hgap,Nat.cast_add,Nat.cast_ofNat,add_assoc] using hm
      · have hm := gap_three_missing (N:=N) hap hmod
        simpa only [f,hgap,Nat.cast_add,Nat.cast_ofNat,add_assoc] using hm
      · have hm := gap_four_missing (N:=N) hap hmod
        simpa only [f,hgap,Nat.cast_add,Nat.cast_ofNat,add_assoc] using hm
  refine ⟨B.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact sixIndices_card q t
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hij,hj,hj6⟩ := hidx w hw
    have hi : w.1≤6 := by omega
    have hi6 : w.1=6 → 7*a<3*N := by omega
    have hcast : (w.1:ℤ)<w.2 := by exact_mod_cast hij
    have hlt := mul_lt_mul_of_pos_left (show q+(w.1:ℤ)<q+w.2 by omega) hap
    exact ⟨hcoord w.1 hi hi6,hcoord w.2 hj hj6,hlt,hnot w hw⟩

#print axioms legal_step
#print axioms gap_two_missing
#print axioms gap_three_missing
#print axioms gap_four_missing
#print axioms gap_five_missing
#print axioms baseMissing_periodic
#print axioms baseMissing_card
#print axioms sixIndices_card
#print axioms six_missing_pairs
end Erdos650ElevenPairs
