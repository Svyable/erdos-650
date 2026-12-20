/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import AffineRankPruning

set_option autoImplicit false

namespace PacketSixteen

/-- Inclusion of two rank intervals bounds the corresponding multiples
of their row steps. No ratios or division are needed. -/
theorem nested_step_bound {l r L R a b p q : ℤ}
    (lo : L ≤ l) (hi : r ≤ R)
    (small : r-l = p*a) (large : R-L = q*b) :
    p*a ≤ q*b := by omega

/-- A cycle of three rational step caps is impossible when their
product is below one, or is one with a strict edge. -/
theorem triangle_step_caps {a b c p q r s t u : ℤ}
    (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (hq : 0 < q) (hs : 0 < s)
    (ab : p*a ≤ q*b) (bc : r*b ≤ s*c) (ca : t*c ≤ u*a)
    (bad : q*s*u < p*r*t ∨
      q*s*u = p*r*t ∧ (p*a < q*b ∨ r*b < s*c ∨ t*c < u*a)) : False := by
  have A : (r*t)*(p*a) ≤ (r*t)*(q*b) := mul_le_mul_of_nonneg_left ab (by positivity)
  have B : (q*t)*(r*b) ≤ (q*t)*(s*c) := mul_le_mul_of_nonneg_left bc (by positivity)
  have C : (q*s)*(t*c) ≤ (q*s)*(u*a) := mul_le_mul_of_nonneg_left ca (by positivity)
  have id₁ : (r*t)*(q*b) = (q*t)*(r*b) := by ring
  have id₂ : (q*t)*(s*c) = (q*s)*(t*c) := by ring
  rw [id₁] at A
  rw [id₂] at B
  rcases bad with bad | ⟨eq, strict⟩
  · have D := mul_lt_mul_of_pos_right bad ha
    rw [show (r*t)*(p*a) = (p*r*t)*a by ring,
      show (q*s)*(u*a) = (q*s*u)*a by ring] at *
    exact D.not_ge (A.trans (B.trans C))
  · have ends : (r*t)*(p*a) = (q*s)*(u*a) := calc
      _ = (p*r*t)*a := by ring
      _ = (q*s*u)*a := by rw [eq]
      _ = _ := by ring
    have impossible : (r*t)*(p*a) < (q*s)*(u*a) := by
      rcases strict with h | h | h
      · have h' := mul_lt_mul_of_pos_left h (mul_pos hr ht)
        rw [id₁] at h'
        exact h'.trans_le (B.trans C)
      · have h' := mul_lt_mul_of_pos_left h (mul_pos hq ht)
        rw [id₂] at h'
        exact (A.trans_lt h').trans_le C
      · exact (A.trans B).trans_lt (mul_lt_mul_of_pos_left h (mul_pos hq hs))
    exact impossible.ne ends

def triangleA : Block := ⟨0,2,5,2,5,7⟩
def triangleB : Block := ⟨1,3,4,4,6,7⟩
def triangleC : Block := ⟨0,3,7,0,3,7⟩
def triangleRows : Family := {triangleA, triangleB, triangleC}

/-- This real menu pattern survives pairwise feasibility. Three rows together
force 2a < 4b, 3b ≤ c, and 2c ≤ 3a. -/
theorem triangleRows_clash : Clash 8 triangleRows := by
  refine .linear fun x ord rows => ?_
  obtain ⟨a,ha₁,ha₂,ha₃,ha₄⟩ := rows triangleA (by decide +kernel)
  obtain ⟨b,hb₁,hb₂,hb₃,hb₄⟩ := rows triangleB (by decide +kernel)
  obtain ⟨c,hc₁,hc₂,hc₃,hc₄⟩ := rows triangleC (by decide +kernel)
  simp only [triangleA, triangleB, triangleC] at *
  have h02 := ord 0 2 (by decide) (by decide)
  have h12 := ord 1 2 (by decide) (by decide)
  exact triangle_step_caps (a:=a) (b:=b) (c:=c) (p:=2) (q:=4)
    (r:=3) (s:=1) (t:=2) (u:=3)
    (by omega) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (Or.inr ⟨by decide, Or.inl (by omega)⟩)

def pairWitness (v : List ℤ) (p q : Block) (a b : ℤ) : Prop :=
  let x := fun i => v[i]?.getD 0
  (∀ i j : Fin 8, i < j → x i.val < x j.val) ∧
  (x p.u - x p.i = a ∧ x p.t - x p.u = a ∧
     x p.v - x p.s = a ∧ x p.j - x p.v = a) ∧
  (x q.u - x q.i = b ∧ x q.t - x q.u = b ∧
     x q.v - x q.s = b ∧ x q.j - x q.v = b) ∧ a ≠ b

theorem triangle_pair_ab : pairWitness [0,5,7,9,13,14,17,21] triangleA triangleB 7 4 := by
  unfold pairWitness
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem triangle_pair_bc : pairWitness [0,4,5,6,8,9,10,12] triangleB triangleC 2 6 := by
  unfold pairWitness
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem triangle_pair_ca : pairWitness [0,2,4,6,7,8,10,12] triangleC triangleA 6 4 := by
  unfold pairWitness
  exact ⟨by decide +kernel, by decide +kernel⟩

end PacketSixteen

#print axioms PacketSixteen.nested_step_bound
#print axioms PacketSixteen.triangle_step_caps
#print axioms PacketSixteen.triangleRows_clash
#print axioms PacketSixteen.triangle_pair_ab
#print axioms PacketSixteen.triangle_pair_bc
#print axioms PacketSixteen.triangle_pair_ca
