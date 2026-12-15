/-
Copyright (c) 2026 Sven Hardy Benson.
Released under the MIT license; see LICENSE.original in this directory.
-/
import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650.F3Ten

/-- Arithmetic superset of the selected pairs used by the 3N Hall argument.
A width-two pair is available only above the strict threshold N < 2*b. -/
def Potential (N u v : Int) : Prop :=
  ∃ b : Int, 0 < b ∧ b ≤ N ∧ b ∣ u ∧
    (v-u=b ∨ (v-u=2*b ∧ N<2*b))

/-- Divisibility of a selected endpoint constrains its index along any
arithmetic progression. This keeps the actual endpoint, not only the gap. -/
theorem potential_index {N a k d : Int} (ha : a ≠ 0)
    (h : Potential N (a*k) (a*(k+d))) :
    ∃ t : Int, d*t=k ∨ d*t=2*k := by
  obtain ⟨b, _, _, ⟨t,ht⟩, hg⟩ := h
  refine ⟨t, ?_⟩
  rcases hg with hg | ⟨hg, _⟩
  · left
    apply Int.eq_of_mul_eq_mul_left ha
    grind
  · right
    apply Int.eq_of_mul_eq_mul_left ha
    grind

/-- At a gap at most N the width-two alternative is forbidden, so
the full gap must divide the actual endpoint. -/
theorem potential_short_index {N a k d : Int} (ha : a ≠ 0)
    (hle : a*d≤N) (h : Potential N (a*k) (a*(k+d))) :
    ∃ t : Int, d*t=k := by
  obtain ⟨b, _, _, ⟨t,ht⟩, hg⟩ := h
  rcases hg with hg | ⟨hg,hwide⟩
  · refine ⟨t,?_⟩
    apply Int.eq_of_mul_eq_mul_left ha
    grind
  · have hd : a*(k+d)-a*k=a*d := by grind
    omega

theorem two_gap_forbidden {N a k : Int} (ha : a ≠ 0)
    (hsmall : 2*a≤N) (hk : k%2 ≠ 0) :
    ¬Potential N (a*k) (a*(k+2)) := by
  intro h
  obtain ⟨t, ht⟩ := potential_short_index ha (by omega : a*2≤N) h
  omega

theorem three_gap_forbidden {N a k : Int} (ha : a ≠ 0)
    (hk : k%3 ≠ 0) : ¬Potential N (a*k) (a*(k+3)) := by
  intro h
  obtain ⟨t, ht|ht⟩ := potential_index ha h <;> omega

theorem four_gap_forbidden {N a k : Int} (ha : a ≠ 0)
    (hk : k%2 ≠ 0) : ¬Potential N (a*k) (a*(k+4)) := by
  intro h
  obtain ⟨t, ht|ht⟩ := potential_index ha h <;> omega

theorem five_gap_forbidden {N a k : Int} (ha : a ≠ 0)
    (hk : k%5 ≠ 0) : ¬Potential N (a*k) (a*(k+5)) := by
  intro h
  obtain ⟨t, ht|ht⟩ := potential_index ha h <;> omega

theorem beyond_twoN_forbidden {N u v : Int} (hd : 2*N < v-u) :
    ¬Potential N u v := by
  rintro ⟨b,hb,hbN,_,hg|⟨hg,_⟩⟩ <;> omega

theorem two_nonzero_mod_three (k : Int) :
    ∃ i j : Int, 0≤i ∧ i<j ∧ j≤2 ∧ (k+i)%3 ≠ 0 ∧ (k+j)%3 ≠ 0 := by
  by_cases h0 : k%3 = 0
  · refine ⟨1,2,?_,?_,?_,?_,?_⟩ <;> omega
  · by_cases h1 : (k+1)%3 = 0
    · refine ⟨0,2,?_,?_,?_,?_,?_⟩ <;> omega
    · refine ⟨0,1,?_,?_,?_,?_,?_⟩ <;> omega

theorem one_nonzero_mod_two (k : Int) :
    ∃ i : Int, 0≤i ∧ i≤1 ∧ (k+i)%2 ≠ 0 := by
  by_cases h0 : k%2 = 0
  · refine ⟨1,?_,?_,?_⟩ <;> omega
  · refine ⟨0,?_,?_,?_⟩ <;> omega

theorem one_nonzero_mod_five (k : Int) :
    ∃ i : Int, 0≤i ∧ i≤1 ∧ (k+i)%5 ≠ 0 := by
  by_cases h0 : k%5 = 0
  · refine ⟨1,?_,?_,?_⟩ <;> omega
  · refine ⟨0,?_,?_,?_⟩ <;> omega

theorem one_nonzero_mod_three (k : Int) :
    ∃ i : Int, 0≤i ∧ i≤1 ∧ (k+i)%3 ≠ 0 := by
  by_cases h0 : k%3 = 0
  · refine ⟨1,?_,?_,?_⟩ <;> omega
  · refine ⟨0,?_,?_,?_⟩ <;> omega

/-- Six consecutive multiples fit strictly inside the open 3N window
when a is strictly below N/2. No endpoint rounding is omitted. -/
theorem six_window {N x a c : Int} (_ha : 0<a) (hsmall : 2*a<N)
    (hc : x<c ∧ c≤x+a) : x<c ∧ c+5*a<x+3*N := by omega

/-- If the fifth-step pair is not longer than 2N, the seventh
multiple is available. This supplies a second fifth-step pair. -/
theorem seven_window {N x a c : Int} (_ha : 0<a) (hfive : 5*a≤2*N)
    (hc : x<c ∧ c≤x+a) : x<c ∧ c+6*a<x+3*N := by omega

theorem half_window {N x a c : Int} (ha : 0<a) (hhalf : 2*a=N)
    (hc : x<c ∧ c≤x+a) : x<c ∧ c+4*a<x+3*N := by omega

/-- Boundary control: the sixth multiple need not fit at a=N/2. -/
example : ¬(10+5*10 < 0+3*20) := by omega

/-- Falsifier: dropping endpoint divisibility is invalid. The gap 3a
can have a legal width-two label even when the start is forbidden. -/
example : 3*(2:Int)=2*3 ∧ ¬Potential 4 2 8 := by
  constructor
  · omega
  · exact three_gap_forbidden (N:=4) (a:=2) (k:=1) (by omega) (by omega)

/-- Positive control: an index divisible by 3 can support the same gap. -/
example : Potential 4 6 12 := by
  refine ⟨3,by omega,by omega,⟨2,by omega⟩,Or.inr ⟨by omega,by omega⟩⟩

/-- Threshold falsifier: when 2a>N, an odd-index doubled gap may be selected. -/
example : Potential 3 2 6 := by
  refine ⟨2,by omega,by omega,⟨1,by omega⟩,Or.inr ⟨by omega,by omega⟩⟩

#print axioms potential_short_index
#print axioms two_gap_forbidden
#print axioms potential_index
#print axioms three_gap_forbidden
#print axioms four_gap_forbidden
#print axioms five_gap_forbidden
#print axioms beyond_twoN_forbidden
#print axioms two_nonzero_mod_three
#print axioms one_nonzero_mod_two
#print axioms one_nonzero_mod_five
#print axioms one_nonzero_mod_three
#print axioms six_window
#print axioms seven_window
#print axioms half_window

end Erdos650.F3Ten
