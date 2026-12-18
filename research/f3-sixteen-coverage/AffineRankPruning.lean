/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import RankLifting
import Mathlib.Tactic

set_option autoImplicit false

namespace PacketSixteen

/-- A point at fraction a/q of one segment cannot pass a point at fraction b/r
of a segment whose two endpoints are both to its right, when a/q ≤ b/r.
The proof uses integer coordinates and requires no division. -/
theorem ordered_affine_point {q r a b xl xr yl yr xu yv : ℤ}
    (hq : 0 < q) (hr : 0 < r) (ha : 0 ≤ a) (haq : a ≤ q)
    (hfrac : r*a ≤ q*b) (hl : xl ≤ yl) (hh : xr ≤ yr) (hy : yl ≤ yr)
    (hx : q*xu = (q-a)*xl + a*xr) (hz : r*yv = (r-b)*yl + b*yr) :
    xu ≤ yv := by
  have i := mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr haq)) (sub_nonneg.mpr hl)
  have j := mul_nonneg (mul_nonneg hr.le ha) (sub_nonneg.mpr hh)
  have k := mul_nonneg (sub_nonneg.mpr hfrac) (sub_nonneg.mpr hy)
  have bal : (q*r)*(yv-xu) =
      (r*(q-a))*(yl-xl) + (r*a)*(yr-xr) + (q*b-r*a)*(yr-yl) := by
    linear_combination q*hz - r*hx
  have non : 0 ≤ (q*r)*(yv-xu) := by
    rw [bal]
    exact add_nonneg (add_nonneg i j) k
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right non (mul_pos hq hr))

/-- A strict endpoint improvement gives strict interpolation at every
proper interior fraction, even after a comparison to a later fraction. -/
theorem strict_ordered_affine_point {q r a b xl xr yl yr xu yv : ℤ}
    (hq : 0 < q) (hr : 0 < r) (ha : 0 < a) (haq : a < q)
    (hfrac : r*a ≤ q*b) (hl : xl ≤ yl) (hh : xr ≤ yr) (hy : yl ≤ yr)
    (strict : xl < yl ∨ xr < yr)
    (hx : q*xu = (q-a)*xl + a*xr) (hz : r*yv = (r-b)*yl + b*yr) :
    xu < yv := by
  have ip := mul_pos hr (sub_pos.mpr haq)
  have jp := mul_pos hr ha
  have i := mul_nonneg ip.le (sub_nonneg.mpr hl)
  have j := mul_nonneg jp.le (sub_nonneg.mpr hh)
  have k := mul_nonneg (sub_nonneg.mpr hfrac) (sub_nonneg.mpr hy)
  have bal : (q*r)*(yv-xu) =
      (r*(q-a))*(yl-xl) + (r*a)*(yr-xr) + (q*b-r*a)*(yr-yl) := by
    linear_combination q*hz - r*hx
  have pos : 0 < (q*r)*(yv-xu) := by
    rw [bal]
    rcases strict with l | h
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos ip (sub_pos.mpr l)) j) k
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos i (mul_pos jp (sub_pos.mpr h))) k
  exact sub_pos.mp (pos_of_mul_pos_right pos (mul_pos hq hr).le)

/-- The interpolation identity for any contiguous subinterval of an AP.
Its use only requires clock equations at the three ranks being compared. -/
theorem affine_subinterval {x : ℕ → ℤ} {i u j : ℕ} {base step s a q : ℤ}
    (hi : x i = base+s*step) (hu : x u = base+(s+a)*step)
    (hj : x j = base+(s+q)*step) :
    q*x u = (q-a)*x i+a*x j := by
  rw [hi,hu,hj]
  ring

/-- Same-coordinate rank comparisons certify the contrapositive: opposite order
at any admissible fractions rules out the two rows. -/
theorem affine_rank_clash {n : ℕ} {S : Family} {i j k l u v : ℕ} {q r a b : ℤ}
    (hq : 0 < q) (hr : 0 < r) (ha : 0 ≤ a) (haq : a ≤ q)
    (frac : r*a ≤ q*b) (lo : i ≤ k) (hi : j ≤ l) (seg : k ≤ l) (opp : v < u)
    (hl : l < n) (hu : u < n)
    (rel : ∀ x : ℕ → ℤ, (∀ p ∈ S, RowEquations x p) →
       q*x u = (q-a)*x i + a*x j ∧ r*x v = (r-b)*x k+b*x l) :
    Clash n S := by
  refine .linear fun x inc rows => ?_
  have le (s t : ℕ) (st : s ≤ t) (ht : t < n) : x s ≤ x t := by
    rcases lt_or_eq_of_le st with e | e
    · exact (inc s t e ht).le
    · simp [e]
  have h := rel x rows
  exact (inc v u opp hu).not_ge
    (ordered_affine_point hq hr ha haq frac (le _ _ lo (seg.trans_lt hl))
      (le _ _ hi hl) (le _ _ seg hl) h.1 h.2)

theorem strict_affine_rank_clash {n : ℕ} {S : Family} {i j k l u v : ℕ} {q r a b : ℤ}
    (hq : 0 < q) (hr : 0 < r) (ha : 0 < a) (haq : a < q)
    (frac : r*a ≤ q*b) (lo : i ≤ k) (hi : j ≤ l) (seg : k ≤ l)
    (strict : i < k ∨ j < l) (opp : v ≤ u) (hl : l < n) (hu : u < n)
    (rel : ∀ x : ℕ → ℤ, (∀ p ∈ S, RowEquations x p) →
       q*x u = (q-a)*x i + a*x j ∧ r*x v = (r-b)*x k+b*x l) :
    Clash n S := by
  refine .linear fun x inc rows => ?_
  have le (s t : ℕ) (st : s ≤ t) (ht : t < n) : x s ≤ x t := by
    rcases lt_or_eq_of_le st with e | e
    · exact (inc s t e ht).le
    · simp [e]
  have h := rel x rows
  have hkl : k < n := seg.trans_lt hl
  exact (le _ _ opp hu).not_gt
    (strict_ordered_affine_point hq hr ha haq frac (le _ _ lo hkl)
      (le _ _ hi hl) (le _ _ seg hl)
      (strict.imp (fun e => inc _ _ e hkl) (fun e => inc _ _ e hl)) h.1 h.2)

/-- Extract fractions of the *entire* progression, not just local midpoints. -/
theorem RowEquations.two {x : ℕ → ℤ} {p : Block}
    (h : RowEquations x p) (tail : p.t = p.j) :
    2*x p.u = x p.i + x p.j := by
  obtain ⟨_, h₁, h₂, _, _⟩ := h
  rw [tail] at h₂
  omega

theorem RowEquations.three {x : ℕ → ℤ} {p : Block}
    (h : RowEquations x p) (join : p.t = p.v) :
    3*x p.u = 2*x p.i + x p.j ∧ 3*x p.v = x p.i + 2*x p.j := by
  obtain ⟨_, h₁, h₂, _, h₄⟩ := h
  rw [join] at h₂
  exact ⟨by omega, by omega⟩

theorem RowEquations.four {x : ℕ → ℤ} {p : Block}
    (h : RowEquations x p) (join : p.t = p.s) :
    4*x p.u = 3*x p.i + x p.j ∧ 4*x p.t = 2*x p.i + 2*x p.j ∧
      4*x p.v = x p.i + 3*x p.j := by
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ := h
  rw [← join] at h₃
  exact ⟨by omega, by omega, by omega⟩

/-- This pair passes the old endpoint comparators and every non-third test
in the unaligned (5,5,5) profile. The first thirds have reverse rank order. -/
def reversedThirds : Family := {⟨0,6,8,6,8,10⟩, ⟨1,5,7,5,7,10⟩}

theorem reversedThirds_clash : Clash 15 reversedThirds := by
  refine affine_rank_clash (q:=3) (r:=3) (a:=1) (b:=1)
    (i:=0) (j:=10) (k:=1) (l:=10) (u:=6) (v:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro x rows
  have p := (rows ⟨0,6,8,6,8,10⟩ (by decide +kernel)).three rfl
  have q := (rows ⟨1,5,7,5,7,10⟩ (by decide +kernel)).three rfl
  constructor
  · simpa using p.1
  · simpa using q.1

end PacketSixteen

#print axioms PacketSixteen.ordered_affine_point
#print axioms PacketSixteen.affine_rank_clash

#print axioms PacketSixteen.RowEquations.two
#print axioms PacketSixteen.RowEquations.three
#print axioms PacketSixteen.RowEquations.four

#print axioms PacketSixteen.strict_ordered_affine_point
#print axioms PacketSixteen.affine_subinterval
#print axioms PacketSixteen.strict_affine_rank_clash

#print axioms PacketSixteen.reversedThirds_clash
