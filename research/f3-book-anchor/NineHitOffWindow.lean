import Std
set_option warningAsError true
set_option autoImplicit false
namespace Erdos650NineHit

/-- Every odd multiple of a 3:2 slot is off the anchor lattice, but twice it
lies on that lattice. This is a divisibility identity, not a phase check. -/
theorem odd_slot_off_anchor {d f : Nat} (hd : 0 < d) (hslot : 2*f = 3*d)
    (k : Nat) : ¬ d ∣ f*(2*k+1) ∧ d ∣ 2*(f*(2*k+1)) := by
  have h₂ : 2*(f*(2*k+1)) = d*(3*(2*k+1)) := by
    calc
      2*(f*(2*k+1)) = (2*f)*(2*k+1) := (Nat.mul_assoc _ _ _).symm
      _ = d*(3*(2*k+1)) := by rw [hslot, Nat.mul_comm 3 d, Nat.mul_assoc]
  refine ⟨?_, ⟨_, h₂⟩⟩
  intro hc
  obtain ⟨t, ht⟩ := hc
  rw [ht, Nat.mul_left_comm] at h₂
  have ht' := Nat.eq_of_mul_eq_mul_left hd h₂
  omega

def IsHalfOffHit (X U d f : Nat) (marks : List Nat) (v : Nat) : Prop :=
  v ∈ marks ∧ X < v ∧ v < U ∧ f ∣ v ∧ ¬ d ∣ v ∧ d ∣ 2*v

/-- The 3:2 row supplies two half-lattice marks, then a third unless the
width is exactly nine anchor steps and the lower endpoint is itself an
excluded half-lattice mark of that row. This applies equally to U=X+3N
and U=X+3N+1, with no numerical bound on X or the steps. -/
theorem three_two_slot_off_hits {X U d f : Nat} {marks : List Nat}
    (hd : 0 < d) (hslot : 2*f = 3*d) (hwidth : X + 9*d ≤ U)
    (hfull : ∀ v : Nat, f ∣ v → X < v → v < U → v ∈ marks) :
    ∃ a, IsHalfOffHit X U d f marks a ∧
      IsHalfOffHit X U d f marks (a+3*d) ∧
      (IsHalfOffHit X U d f marks (a+6*d) ∨
        (U = X+9*d ∧ a = X+3*d ∧ f ∣ X ∧ ¬ d ∣ X)) := by
  let k := (X+f)/(2*f)
  let a := 2*f*k+f
  have hp : 0 < 2*f := by omega
  have heq : (2*f)*k + (X+f)%(2*f) = X+f := Nat.div_add_mod _ _
  have hm := Nat.mod_lt (X+f) hp
  have hal : X < a := by dsimp [a]; omega
  have hau : a ≤ X+3*d := by dsimp [a]; omega
  have seq (j : Nat) : a+3*d*j = f*(2*(k+j)+1) := by
    rw [← hslot]
    simp [a, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]
  have hit (j : Nat) (hu : a+3*d*j < U) :
      IsHalfOffHit X U d f marks (a+3*d*j) := by
    have hdvd : f ∣ a+3*d*j := ⟨_, seq j⟩
    have hlow : X < a+3*d*j := by omega
    have hr := odd_slot_off_anchor hd hslot (k+j)
    refine ⟨hfull _ hdvd hlow hu, hlow, hu, hdvd, ?_⟩
    simpa [seq j] using hr
  have h0 : IsHalfOffHit X U d f marks a := by
    simpa using hit 0 (by simp; omega)
  have h1 : IsHalfOffHit X U d f marks (a+3*d) := by
    simpa using hit 1 (by simp; omega)
  refine ⟨a, h0, h1, ?_⟩
  by_cases h : a+6*d < U
  · left
    have he : a+3*d*2 = a+6*d := by omega
    simpa [he] using hit 2 (he ▸ h)
  · right
    have ha : a = X+3*d := by omega
    refine ⟨by omega, ha, ?_, ?_⟩
    · have hx : X = a-2*f := by omega
      rw [hx]
      exact Nat.dvd_sub h0.2.2.2.1 ⟨2, Nat.mul_comm _ _⟩
    · intro hx
      have hbad : d ∣ X+3*d := Nat.dvd_add hx ⟨3, Nat.mul_comm _ _⟩
      exact h0.2.2.2.2.1 (ha ▸ hbad)

#print axioms odd_slot_off_anchor
#print axioms three_two_slot_off_hits

end Erdos650NineHit
