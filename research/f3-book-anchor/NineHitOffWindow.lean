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


/-- At the two-mark 3:2 seam, a selected 5:2 row supplies one of the four
specific third half-lattice marks, or two further half-lattice marks.
The offsets are in half-anchor steps. -/
theorem five_two_slot_at_three_two_seam {X U d f g : Nat} {marks : List Nat}
    (hd : 0 < d) (hf : 2*f = 3*d) (hg : 2*g = 5*d)
    (hU : U = X + 9*d) (hXf : f ∣ X) (hXd : ¬ d ∣ X)
    (hfull : ∀ v : Nat, g ∣ v → X < v → v < U → v ∈ marks) :
    ∃ r, d = 2*r ∧
      (IsHalfOffHit X U d g marks (X+2*r) ∨
       IsHalfOffHit X U d g marks (X+16*r) ∨
       IsHalfOffHit X U d g marks (X+10*r) ∨
       (IsHalfOffHit X U d g marks (X+4*r) ∧
         IsHalfOffHit X U d g marks (X+14*r)) ∨
       IsHalfOffHit X U d g marks (X+8*r)) := by
  let r := d/2
  have hd' : d = 2*r := by dsimp [r]; omega
  have hr : 0 < r := by omega
  have hf' : f = 3*r := by omega
  have hg' : g = 5*r := by omega
  obtain ⟨t, ht⟩ := hXf
  have htodd : t % 2 = 1 := by
    by_cases he : t % 2 = 0
    · exfalso
      apply hXd
      have ht' : t = 2*(t/2) := by omega
      refine ⟨3*(t/2), ?_⟩
      calc
        X = f*t := ht
        _ = (3*r)*(2*(t/2)) := by rw [hf', ← ht']
        _ = d*(3*(t/2)) := by
          rw [hd']
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    · omega
  let y := 3*t
  have hxy : X = r*y := by
    rw [ht, hf']
    simp [y, Nat.mul_assoc, Nat.mul_left_comm]
  have hres : y % 30 = 3 ∨ y % 30 = 9 ∨ y % 30 = 15 ∨
      y % 30 = 21 ∨ y % 30 = 27 := by dsimp [y]; omega
  have port (j : Nat) (hj₀ : 0 < j) (hj₁ : j < 18)
      (hj : (y+j)%10 = 5) : IsHalfOffHit X U d g marks (X+j*r) := by
    let k := (y+j)/10
    have hY : y+j = 10*k+5 := by dsimp [k]; omega
    have hv : X+j*r = g*(2*k+1) := by
      calc
        X+j*r = r*(y+j) := by rw [hxy, Nat.mul_add, Nat.mul_comm r j]
        _ = r*(10*k+5) := by rw [hY]
        _ = g*(2*k+1) := by
          rw [hg']
          simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          calc
            r*(10*k) = r*((2*5)*k) := rfl
            _ = 2*(r*(5*k)) := by rw [Nat.mul_assoc 2 5 k, Nat.mul_left_comm r 2]
    have hlo : X < X+j*r := by
      have hjr := Nat.mul_pos hj₀ hr
      omega
    have hhi : X+j*r < U := by
      have hh := Nat.mul_lt_mul_of_pos_right hj₁ hr
      rw [hU, hd']
      omega
    have hdvd : g ∣ X+j*r := ⟨_, hv⟩
    have h₂ : 2*(X+j*r) = d*(5*(2*k+1)) := by
      calc
        2*(X+j*r) = (2*g)*(2*k+1) := by rw [hv, Nat.mul_assoc]
        _ = d*(5*(2*k+1)) := by rw [hg, Nat.mul_comm 5 d, Nat.mul_assoc]
    refine ⟨hfull _ hdvd hlo hhi, hlo, hhi, hdvd, ?_, ⟨_, h₂⟩⟩
    intro hvd
    obtain ⟨u, hu⟩ := hvd
    rw [hu, Nat.mul_left_comm] at h₂
    have hu' := Nat.eq_of_mul_eq_mul_left hd h₂
    omega
  refine ⟨r, hd', ?_⟩
  rcases hres with h | h | h | h | h
  · exact Or.inl (port 2 (by decide) (by decide) (by omega))
  · exact Or.inr (Or.inl (port 16 (by decide) (by decide) (by omega)))
  · exact Or.inr (Or.inr (Or.inl (port 10 (by decide) (by decide) (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨port 4 (by decide) (by decide) (by omega), port 14 (by decide) (by decide) (by omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (port 8 (by decide) (by decide) (by omega)))))
#print axioms five_two_slot_at_three_two_seam

end Erdos650NineHit
