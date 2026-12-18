/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import PacketClosure

set_option autoImplicit false

namespace PacketSixteen

/-- A long row necessarily has seven progression points. Its two exterior
marks are not free coordinates: they are members of the same ranked window. -/
theorem Realizes.seven_points {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {a : ℤ} {b : Block}
    (h : Realizes x n L H s a b) (hl : Long b) :
    ∃ w z : ℕ, w < b.i ∧ b.j < z ∧ z < n ∧
      x b.i = x w+a ∧ x b.u = x w+2*a ∧ x b.t = x w+3*a ∧
      x b.v = x w+4*a ∧ x b.j = x w+5*a ∧ x z = x w+6*a := by
  obtain ⟨w,z,hw,hj,hz,hprev,hnext⟩ := h.extra hl
  obtain ⟨ha,hb,hc,hd⟩ := h.ap
  obtain ⟨_, join, _⟩ := hl
  rw [← join] at hc
  exact ⟨w,z,hw,hj,hz,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- If every permissible completion of a pair contradicts the rank order,
no larger Hall family containing the two actual rows can be realized. -/
theorem Model.reject_outer_pair {x : ℕ → ℤ} {n L H : ℕ} {s : Bool}
    {S : Family} {p q : Block} (h : Model x n L H s S)
    (hp : p ∈ S) (hq : q ∈ S) (hl : Long p)
    (cert : ∀ (w z : ℕ) (a b : ℤ), w < p.i → p.j < z → z < n →
      x p.i = x w+a → x p.u = x w+2*a → x p.t = x w+3*a →
      x p.v = x w+4*a → x p.j = x w+5*a → x z = x w+6*a →
      x q.u - x q.i = b → x q.t - x q.u = b →
      x q.v - x q.s = b → x q.j - x q.v = b → False) : False := by
  obtain ⟨a,ha⟩ := h.blocks p hp
  obtain ⟨b,hb⟩ := h.blocks q hq
  obtain ⟨w,z,hwi,hjz,hzn,hi,hu,ht,hv,hj,hz⟩ := ha.seven_points hl
  exact cert w z a b hwi hjz hzn hi hu ht hv hj hz hb.ap.1 hb.ap.2.1
    hb.ap.2.2.1 hb.ap.2.2.2

def outerLong : Block := ⟨1,2,3,3,4,13⟩
def outerShort : Block := ⟨0,2,10,0,2,10⟩

/-- A genuine pair from the fifteen-mark menu. Extrapolating the long row
left forces rank 0; doubling the gap from rank 0 to rank 2 then hits rank
4 in one row and rank 10 in the other. -/
theorem Model.outer_pair_control {x : ℕ → ℤ} {L H : ℕ} {s : Bool} {S : Family}
    (h : Model x 15 L H s S) (hp : outerLong ∈ S) (hq : outerShort ∈ S) : False := by
  refine h.reject_outer_pair hp hq (by simp [Long, outerLong]) ?_
  intro w z a b hw _ _ _ hu _ hv _ _ hs ht _ _
  simp only [outerLong,outerShort] at hw hu hv hs ht
  have ew : w = 0 := by omega
  subst w
  have ord := h.frame.increasing 4 10 (by decide) (by decide)
  omega

/-- The outer-edge rule is stronger than just the two truncated row identities:
the following strictly increasing integer coordinates realize both truncated
progressions, with distinct steps 20 and 50. -/
theorem outer_pair_truncated_control :
    ∃ pos : Fin 15 → ℤ,
      (∀ i j : Fin 15, i < j → pos i < pos j) ∧
      RowEquations (fun i => if h : i < 15 then pos ⟨i,h⟩ else 0) outerLong ∧
      RowEquations (fun i => if h : i < 15 then pos ⟨i,h⟩ else 0) outerShort := by
  let pos : Fin 15 → ℤ := fun i => ([-30,0,20,40,60,61,62,63,64,65,70,71,72,80,81] : List ℤ)[i.val]?.getD 0
  refine ⟨pos, by decide +kernel, ⟨20, by decide +kernel⟩, ⟨50, ?_⟩⟩
  decide +kernel

def sharedLong : Block := ⟨1,2,3,3,4,10⟩
def sharedFour : Block := ⟨0,2,4,2,4,11⟩
def sharedThree : Block := ⟨0,3,12,0,3,12⟩

/-- One neighbor forces the same long-row extension to rank 11, while
the other forces it to rank 12. The witness must be shared. -/
theorem Model.shared_outer_control {x : ℕ → ℤ} {n L H : ℕ} {s : Bool} {S : Family}
    (h : Model x n L H s S) (ha : sharedLong ∈ S)
    (hb : sharedFour ∈ S) (hc : sharedThree ∈ S) : False := by
  obtain ⟨a,pa⟩ := h.blocks sharedLong ha
  obtain ⟨b,pb⟩ := h.blocks sharedFour hb
  obtain ⟨c,pc⟩ := h.blocks sharedThree hc
  obtain ⟨w,z,hw,_,_,_,hu,ht,_,_,hz⟩ :=
    pa.seven_points (by simp [Long,sharedLong])
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := pb.ap
  obtain ⟨hc₁,hc₂,_,_⟩ := pc.ap
  have hcut := pc.shape.2.2.2.2.2.1
  simp only [sharedLong,sharedFour,sharedThree] at *
  have ew : w = 0 := by omega
  subst w
  have e₁ : x z = x 11 := by omega
  have e₂ : x z = x 12 := by omega
  exact (h.frame.increasing 11 12 (by decide) hcut).ne (e₁.symm.trans e₂)

end PacketSixteen

#print axioms PacketSixteen.Realizes.seven_points
#print axioms PacketSixteen.Model.reject_outer_pair
#print axioms PacketSixteen.Model.outer_pair_control
#print axioms PacketSixteen.outer_pair_truncated_control

#print axioms PacketSixteen.Model.shared_outer_control
