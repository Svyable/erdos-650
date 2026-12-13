import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos650Three.TightFifteen

def scale : ℕ := 421
def origin : ℕ := 110796530642924944117119659579566385

def rows : Finset (ℕ×ℕ) :=
  {(389,202),(391,198),(393,202),(395,190),(397,198),
   (399,190),(401,190),(403,182),(405,190),(407,178),
   (409,182),(411,178),(415,170),(417,178),(421,170)}

def labels : Finset ℕ := rows.image Prod.fst
def marks : Finset ℕ := {170,178,182,190,198,202,585,589,591,595,980,988,992,1000,1012}

theorem tight_card : labels.card=15 ∧ marks.card=15 := by decide +kernel

theorem row_check : ∀ p∈rows,
    0<p.1 ∧ p.1≤scale ∧ 0<p.2 ∧ p.2≤p.1 ∧
    p.1∣origin+p.2 ∧ p.2+2*p.1<3*scale ∧ 3*scale≤p.2+3*p.1 ∧
    p.2∈marks ∧ p.2+p.1∈marks ∧ p.2+2*p.1∈marks := by
  decide +kernel

theorem generated_marks :
    rows.biUnion (fun p => ({p.2,p.2+p.1,p.2+2*p.1}:Finset ℕ))=marks := by
  decide +kernel

/-- Symbolic exhaustion, adapted from the independently checked
Erdos650Three.LemmCounterexample.exhaust_three (PR #47). -/
private theorem exhaust {a d x N y : ℕ}
    (hd : d≤a) (hfirst : a∣x+d) (hnext : 3*N≤d+3*a)
    (hlo : x<y) (hhi : y<x+3*N) (hy : a∣y) :
    y-x=d ∨ y-x=d+a ∨ y-x=d+2*a := by
  have hle : x+d≤y := by
    by_contra! hh
    have hsub : a∣(x+d)-y := Nat.dvd_sub hfirst hy
    have hpos : 0<(x+d)-y := by omega
    have hbound := Nat.le_of_dvd hpos hsub
    omega
  obtain ⟨t,ht⟩ := Nat.dvd_sub hy hfirst
  have he : y=x+d+a*t := by omega
  have ht3 : t<3 := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left a hh
    rw [Nat.mul_comm a 3] at hmul
    omega
  rw [Nat.mul_comm a t] at he
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl <;> omega

/-- A genuine tight fifteen-label window, not merely a graph. -/
theorem exact_offsets (d : ℕ) :
    d∈marks ↔ 0<d ∧ d<3*scale ∧ ∃ a∈labels,a∣origin+d := by
  constructor
  · intro hd
    rw [←generated_marks] at hd
    obtain ⟨p,hp,hpd⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨_,_,hd0,_,hdiv,hhi,_,_,_,_⟩ := row_check p hp
    have ha : p.1∈labels := Finset.mem_image_of_mem _ hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hpd
    rcases hpd with rfl|rfl|rfl
    · exact ⟨hd0,by omega,p.1,ha,hdiv⟩
    · refine ⟨by omega,by omega,p.1,ha,?_⟩
      rw [←Nat.add_assoc]
      exact Nat.dvd_add hdiv (dvd_refl _)
    · refine ⟨by omega,by omega,p.1,ha,?_⟩
      rw [←Nat.add_assoc]
      exact Nat.dvd_add hdiv (dvd_mul_left _ _)
  · rintro ⟨hd0,hdhi,a,ha,hdiv⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,_,hda,hfirst,_,hnext,h0,h1,h2⟩ := row_check p hp
    have he := exhaust hda hfirst hnext (show origin<origin+d by omega)
      (show origin+d<origin+3*scale by omega) hdiv
    rw [Nat.add_sub_cancel_left] at he
    rcases he with he|he|he
    · rwa [he]
    · rwa [he]
    · rwa [he]

def matching : Finset (ℕ×ℕ) :=
  {(389,202),(391,589),(393,595),(395,980),(397,198),
   (399,988),(401,190),(403,182),(405,1000),(407,992),
   (409,591),(411,178),(415,585),(417,1012),(421,170)}

/-- Both projections are bijective onto the two fifteen-element sets;
each edge is a genuine divisibility edge in the window. -/
theorem matching_control : matching.card=15 ∧
    matching.image Prod.fst=labels ∧ matching.image Prod.snd=marks ∧
    ∀ p∈matching,p.1∣origin+p.2 := by
  decide +kernel

#print axioms tight_card
#print axioms row_check
#print axioms generated_marks
#print axioms exact_offsets
#print axioms matching_control

end Erdos650Three.TightFifteen
