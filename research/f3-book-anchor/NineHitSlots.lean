import Std
set_option warningAsError true
set_option autoImplicit false
namespace Erdos650NineHit

def commensurateSteps (labels : List Nat) (d : Nat) : List Nat :=
  labels.filter (fun f => decide (d ∣ 2*f))

/-- There are at most five commensurate slots and one two-hit exception.
At N = 3d, the exception is not noncommensurate, so the budget is only
five. With the 5:2 slot absent on that seam, it sharpens to four. -/
theorem nine_hit_slot_budget {N d : Nat} {labels : List Nat} {exception : Nat}
    (hd : 0 < d) (hhi : 3*N ≤ 10*d)
    (hnod : labels.Nodup) (hsteps : ∀ f ∈ labels, d ≤ f ∧ f ≤ N)
    (he : exception ≤ 1) (hseam : N = 3*d → exception = 0) :
    (commensurateSteps labels d).length + exception ≤ 6 ∧
      (N = 3*d → (commensurateSteps labels d).length + exception ≤ 5) ∧
      (N = 3*d → (∀ f ∈ labels, 2*f ≠ 5*d) →
        (commensurateSteps labels d).length + exception ≤ 4) := by
  let C := commensurateSteps labels d
  let slot (f : Nat) := (2*f)/d
  have slot_spec {f : Nat} (hf : f ∈ C) : f ∈ labels ∧ 2*f = d*(slot f) := by
    have hf' := List.mem_filter.mp hf
    have hzero := Nat.mod_eq_zero_of_dvd (of_decide_eq_true hf'.2)
    have h := Nat.div_add_mod (2*f) d
    exact ⟨hf'.1, by simp [slot, hzero] at h ⊢; exact h.symm⟩
  have slot_bounds {f : Nat} (hf : f ∈ C) : 2 ≤ slot f ∧ slot f ≤ 6 := by
    obtain ⟨hf', heq⟩ := slot_spec hf
    obtain ⟨hf₀, hf₁⟩ := hsteps f hf'
    have h₂ : 2 ≤ slot f := by
      by_cases hm : 2 ≤ slot f
      · exact hm
      have hmul := Nat.mul_lt_mul_of_pos_left (show slot f < 2 by omega) hd
      have he' : d*2 = 2*d := Nat.mul_comm _ _
      omega
    have h₆ : slot f ≤ 6 := by
      by_cases hm : slot f ≤ 6
      · exact hm
      have hmul := Nat.mul_le_mul_left d (show 7 ≤ slot f by omega)
      have he' : d*7 = 7*d := Nat.mul_comm _ _
      omega
    exact ⟨h₂, h₆⟩
  have hCnod : C.Nodup := List.Sublist.nodup List.filter_sublist hnod
  have hSnod : (C.map slot).Nodup := List.pairwise_map.mpr <|
    hCnod.imp_of_mem (fun hi hj hn heq => by
      have hi' := (slot_spec hi).2
      have hj' := (slot_spec hj).2
      rw [heq] at hi'
      exact hn (by omega))
  have hlen {bound : List Nat} (hmem : ∀ f ∈ C, slot f ∈ bound) :
      C.length ≤ bound.length := by
    have hs : C.map slot ⊆ bound := by
      intro v hv
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
      exact hmem _ hf
    simpa using hSnod.length_le_of_subset hs
  have hfive : C.length ≤ 5 := by
    have h := hlen (bound := [2,3,4,5,6]) (fun f hf => by
      have hb := slot_bounds hf
      simp
      omega)
    simpa using h
  change C.length + exception ≤ 6 ∧
    (N = 3*d → C.length + exception ≤ 5) ∧
    (N = 3*d → (∀ f ∈ labels, 2*f ≠ 5*d) → C.length + exception ≤ 4)
  refine ⟨by omega, ?_, ?_⟩
  · intro hs
    have he' := hseam hs
    omega
  · intro hs hmissing
    have hfour : C.length ≤ 4 := by
      have hb := hlen (bound := [2,3,4,6]) (fun f hf => by
        have hs' := slot_bounds hf
        have hf' := slot_spec hf
        have hmiss : slot f ≠ 5 := by
          intro hh
          rw [hh, Nat.mul_comm d 5] at hf'
          exact hmissing f hf'.1 hf'.2
        simp
        omega)
      simpa using hb
    have he' := hseam hs
    omega

#print axioms nine_hit_slot_budget


private def pairCap (n : Nat) : Nat := n * (n - 1) / 2

/-- Away from the 3d=N seam there can be six slots including the
two-hit exception. The equally spaced triple is still fatal: no free
mark is adjacent to all three, so the cross budget is only six. -/
theorem regular_three_fixed_ledger (q u slots cross inside : Nat)
    (hu₃ : 3 ≤ u) (hu₆ : u ≤ 6) (hq₁ : 10 + u ≤ q)
    (hs : slots ≤ 6) (hc : q ≤ slots + (pairCap u - 3))
    (hjoin : u = 6 → q ≤ slots + (cross + inside))
    (hcross : cross ≤ 6) (hinside : inside ≤ 3) : False := by
  have hu : u = 6 := by
    have small : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> simp [pairCap] at hc <;> omega
  have h := hjoin hu
  omega

/-- Four half-lattice marks already force six unavailable pairs; the
unconditional six-slot upper budget is enough. -/
theorem four_fixed_ledger (q u slots : Nat)
    (hu₄ : 4 ≤ u) (hu₆ : u ≤ 6) (hq₁ : 10 + u ≤ q)
    (hs : slots ≤ 6) (hc : q ≤ slots + (pairCap u - 6)) : False := by
  have small : u = 4 ∨ u = 5 ∨ u = 6 := by omega
  rcases small with rfl | rfl | rfl <;> simp [pairCap] at hc <;> omega

#print axioms regular_three_fixed_ledger
#print axioms four_fixed_ledger



/-- A selected divisor has three consecutive full-row hits except in
the aligned top-step case. The phase with one more integer at the right
endpoint cannot produce this exception. -/
theorem three_consecutive_or_exception {X U N f : Nat}
    (hf : 0 < f) (hfN : f ≤ N) (hw : X+3*N ≤ U) :
    (∃ a, X < a ∧ a+2*f < U ∧ f ∣ a) ∨
      (f = N ∧ U = X+3*N ∧ f ∣ X) := by
  let a := f*(X/f+1)
  have hdiv := Nat.div_add_mod X f
  have hmod := Nat.mod_lt X hf
  have ha : f ∣ a := ⟨_, rfl⟩
  have haEq : a = f*(X/f)+f := by simp [a, Nat.mul_add]
  have hlo : X < a := by omega
  have hhi : a ≤ X+f := by omega
  by_cases h : a+2*f < U
  · exact Or.inl ⟨a, hlo, h, ha⟩
  · right
    refine ⟨by omega, by omega, ?_⟩
    have hx : X = a-f := by omega
    rw [hx]
    exact Nat.dvd_sub ha ⟨1, (Nat.mul_one _).symm⟩

/-- In the seam case N = 3d, even the sole two-hit exception is a
commensurate row; every noncommensurate row has a charge candidate. -/
theorem noncommensurate_has_three_at_seam {X U N d f : Nat}
    (hf : 0 < f) (hfN : f ≤ N) (hw : X+3*N ≤ U)
    (hN : N = 3*d) (hn : ¬ d ∣ 2*f) :
    ∃ a, X < a ∧ a+2*f < U ∧ f ∣ a := by
  rcases three_consecutive_or_exception hf hfN hw with h | h
  · exact h
  · exfalso
    apply hn
    exact ⟨6, by have he := h.1; rw [he, hN]; omega⟩

#print axioms three_consecutive_or_exception
#print axioms noncommensurate_has_three_at_seam

end Erdos650NineHit
