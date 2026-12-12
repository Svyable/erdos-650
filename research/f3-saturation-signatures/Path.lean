import Mathlib
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Saturation
open Finset

/-- Two increasing three-point sets whose sumset has minimal size five
must have the same constant step. The five cells of a monotone lattice
path exhaust the sumset, and the remaining cells have no spare ranks. -/
theorem minimal_path_three (C : Finset ℤ) (x₀ x₁ x₂ y₀ y₁ y₂ : ℤ)
    (hx₁ : x₀<x₁) (hx₂ : x₁<x₂) (hy₁ : y₀<y₁) (hy₂ : y₁<y₂)
    (hc : C.card≤5)
    (h : ∀ x∈({x₀,x₁,x₂}:Finset ℤ), ∀ y∈({y₀,y₁,y₂}:Finset ℤ), x+y∈C) :
    x₁-x₀=x₂-x₁ ∧ y₁-y₀=y₂-y₁ ∧ x₁-x₀=y₁-y₀ := by
  classical
  let a := x₀+y₀
  let b := x₁+y₀
  let c := x₂+y₀
  let d := x₂+y₁
  let e := x₂+y₂
  have hab : a<b := by dsimp [a,b]; omega
  have hbc : b<c := by dsimp [b,c]; omega
  have hcd : c<d := by dsimp [c,d]; omega
  have hde : d<e := by dsimp [d,e]; omega
  have hF : ({a,b,c,d,e}:Finset ℤ).card=5 := by
    have hac : a≠c := by omega
    have had : a≠d := by omega
    have hae : a≠e := by omega
    have hbd : b≠d := by omega
    have hbe : b≠e := by omega
    have hce : c≠e := by omega
    simp [ne_of_lt hab,ne_of_lt hbc,ne_of_lt hcd,ne_of_lt hde,hac,had,hae,hbd,hbe,hce]
  have hsub : ({a,b,c,d,e}:Finset ℤ)⊆C := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact h x₀ (by simp) y₀ (by simp)
    · exact h x₁ (by simp) y₀ (by simp)
    · exact h x₂ (by simp) y₀ (by simp)
    · exact h x₂ (by simp) y₁ (by simp)
    · exact h x₂ (by simp) y₂ (by simp)
  have heq : ({a,b,c,d,e}:Finset ℤ)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h11 := h x₁ (by simp) y₁ (by simp)
  have h01 := h x₀ (by simp) y₁ (by simp)
  have h12 := h x₁ (by simp) y₂ (by simp)
  have h02 := h x₀ (by simp) y₂ (by simp)
  rw [← heq] at h11 h01 h12 h02
  simp only [Finset.mem_insert,Finset.mem_singleton] at h11 h01 h12 h02
  dsimp [a,b,c,d,e] at h11 h01 h12 h02
  omega

/-- The 3×3 full AP rectangle with at most five last coordinates
cannot have distinct gaps: the saturated path forces a repeated gap. -/
theorem full_three_ap_path (C : Finset ℤ) (a b c u v w : ℤ)
    (hab : a<b) (hbc : b<c) (huv : u<v) (hvw : v<w)
    (hc : C.card≤5)
    (hAP : ∀ x∈({a,b,c}:Finset ℤ), ∀ y∈({u,v,w}:Finset ℤ), 2*y-x∈C) :
    w-c=u-b ∨ w-b=u-a := by
  have h := minimal_path_three C (-c) (-b) (-a) (2*u) (2*v) (2*w)
    (by omega) (by omega) (by omega) (by omega) hc (by
      intro x hx y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hx' : -x∈({a,b,c}:Finset ℤ) := by
        rcases hx with rfl|rfl|rfl <;> simp
      obtain ⟨t,ht,he⟩ : ∃ t∈({u,v,w}:Finset ℤ), y=2*t := by
        rcases hy with rfl|rfl|rfl
        · exact ⟨u,by simp,rfl⟩
        · exact ⟨v,by simp,rfl⟩
        · exact ⟨w,by simp,rfl⟩
      have hh := hAP (-x) hx' t ht
      convert hh using 1; omega)
  omega

#print axioms minimal_path_three
#print axioms full_three_ap_path
end Erdos650Saturation
