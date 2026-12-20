import NineHit

/-!
# Turning a noncommensurate row into an off-anchor gap

This is the arithmetic adapter for an interior three-hit block on an integer
coordinate line. It does not yet construct the blocks or count the marks in
the original real-window model.
-/

namespace Erdos650NineHit

/-- A positive oriented gap records a step either directly or doubled.
The two ranges do not overlap. -/
def EncodesStep (N f g : Int) : Prop :=
  (Short N f ∧ g = f) ∨ (3 * N ≤ 4 * f ∧ 0 < f ∧ f ≤ N ∧ g = 2 * f)

theorem encodesStep_unique {N f₁ f₂ g : Int}
    (h₁ : EncodesStep N f₁ g) (h₂ : EncodesStep N f₂ g) : f₁ = f₂ := by
  unfold EncodesStep Short at h₁ h₂
  omega

theorem encoded_gap_admissible {N f g : Int}
    (h : EncodesStep N f g) : Gap N g := by
  unfold EncodesStep Gap Short at *
  omega

/-- Four hits force a short charge unless the row's doubled step belongs
to the anchor lattice. -/
theorem four_hits_off_pair {d x f : Int} (hne : ¬ d ∣ 2 * f) :
    (¬ d ∣ x ∧ ¬ d ∣ x + f) ∨
    (¬ d ∣ x + f ∧ ¬ d ∣ x + 2 * f) ∨
    (¬ d ∣ x + 2 * f ∧ ¬ d ∣ x + 3 * f) := by
  have sep (a b : Int) (h : b - a = 2 * f) (ha : d ∣ a) (hb : d ∣ b) : False :=
    hne (h ▸ Int.dvd_sub hb ha)
  by_cases h₀ : d ∣ x
  · have h₂ : ¬ d ∣ x + 2 * f := fun h => sep x (x + 2 * f) (by omega) h₀ h
    by_cases h₁ : d ∣ x + f
    · exact Or.inr (Or.inr ⟨h₂, fun h => sep (x + f) (x + 3 * f) (by omega) h₁ h⟩)
    · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
  · by_cases h₁ : d ∣ x + f
    · have h₃ : ¬ d ∣ x + 3 * f := fun h => sep (x + f) (x + 3 * f) (by omega) h₁ h
      by_cases h₂ : d ∣ x + 2 * f
      · have hd : d ∣ f := by
          have hh := Int.dvd_sub h₂ h₁
          rwa [show x + 2 * f - (x + f) = f by omega] at hh
        have hh := Int.dvd_add hd hd
        rw [show f + f = 2 * f by omega] at hh
        exact (hne hh).elim
      · exact Or.inr (Or.inr ⟨h₂, h₃⟩)
    · exact Or.inl ⟨h₀, h₁⟩

/-- The exact charge property, including the fact that any long charge
has its middle point on the anchor. -/
def OffCharge (N d f a b : Int) : Prop :=
  a < b ∧ (¬ d ∣ a) ∧ (¬ d ∣ b) ∧ EncodesStep N f (b - a) ∧
    (b - a = 2 * f → d ∣ a + f)

theorem offCharge_unique {N d f₁ f₂ a b : Int}
    (h₁ : OffCharge N d f₁ a b) (h₂ : OffCharge N d f₂ a b) :
    f₁ = f₂ :=
  encodesStep_unique h₁.2.2.2.1 h₂.2.2.2.1

theorem offCharge_long_avoids_half_lattice {N d f a b : Int}
    (h : OffCharge N d f a b) (hne : ¬ d ∣ 2 * f)
    (hgap : b - a = 2 * f) (ha : d ∣ 2 * a) : False := by
  have hm : d ∣ a + f := h.2.2.2.2 hgap
  have hm' : d ∣ a + b := by
    have hh := Int.dvd_add hm hm
    rwa [show (a + f) + (a + f) = a + b by omega] at hh
  exact hne (hgap ▸ long_pair_same_residue ha hm')

/-- If three consecutive hits lie in the open interval, the row has an
off-anchor charge, provided every in-window multiple in that row is a
mark. Looking one step past each end decides whether the charge can be
short. If neither extension fits, the width pays for the long charge. -/
theorem exists_offCharge {N left d f x : Int} {marks : Int → Prop}
    (hf : 0 < f) (hshort : Short N f)
    (hne : ¬ d ∣ 2 * f) (hx : left < x)
    (h₃ : x + 2 * f < left + 3 * N)
    (hmarks : ∀ j : Int, left < x + j * f → x + j * f < left + 3 * N →
      marks (x + j * f)) :
    ∃ a b, marks a ∧ marks b ∧ OffCharge N d f a b := by
  have mk (a : Int) (ha : marks a) (hb : marks (a + f))
      (hda : ¬ d ∣ a) (hdb : ¬ d ∣ a + f) :
      ∃ a b, marks a ∧ marks b ∧ OffCharge N d f a b := by
    refine ⟨a, a + f, ha, hb, by omega, hda, hdb, Or.inl ⟨hshort, by omega⟩, ?_⟩
    omega
  have first : marks x := by simpa using hmarks 0 (by simp; omega) (by simp; omega)
  have second : marks (x + f) := by simpa using hmarks 1 (by simp; omega) (by simp; omega)
  have third : marks (x + 2 * f) := hmarks 2 (by omega) h₃
  by_cases hright : x + 3 * f < left + 3 * N
  · have fourth : marks (x + 3 * f) := hmarks 3 (by omega) hright
    rcases four_hits_off_pair (x := x) hne with hh | hh | hh
    · exact mk x first second hh.1 hh.2
    · rw [show x + 2 * f = (x + f) + f by omega] at third hh
      exact mk (x + f) second third hh.1 hh.2
    · rw [show x + 3 * f = (x + 2 * f) + f by omega] at fourth hh
      exact mk (x + 2 * f) third fourth hh.1 hh.2
  by_cases hleft : left < x - f
  · have zeroth : marks (x - f) := by
      have hh := hmarks (-1) (by omega) (by omega)
      simpa [Int.sub_eq_add_neg] using hh
    have e₁ : x - f + f = x := by omega
    have e₂ : x - f + 2 * f = x + f := by omega
    have e₃ : x - f + 3 * f = x + 2 * f := by omega
    have hh := four_hits_off_pair (x := x - f) hne
    rw [e₁, e₂, e₃] at hh
    rcases hh with hh | hh | hh
    · exact mk (x - f) zeroth (by rw [e₁]; exact first) hh.1 (by rw [e₁]; exact hh.2)
    · exact mk x first second hh.1 hh.2
    · rw [show x + 2 * f = (x + f) + f by omega] at third hh
      exact mk (x + f) second third hh.1 hh.2
  by_cases hm : d ∣ x + f
  · have off (a b : Int) (hab : b - a = f) (ha : d ∣ a) (hb : d ∣ b) : False := by
      have hd := Int.dvd_sub hb ha
      rw [hab] at hd
      have hh := Int.dvd_add hd hd
      rw [show f + f = 2 * f by omega] at hh
      exact hne hh
    refine ⟨x, x + 2 * f, first, third, by omega, ?_, ?_, ?_, fun _ => hm⟩
    · exact fun h => off x (x + f) (by omega) h hm
    · exact fun h => off (x + f) (x + 2 * f) (by omega) hm h
    · exact Or.inr ⟨by omega, hf, hshort.2, by omega⟩
  · by_cases hd : d ∣ x
    · have h : ¬ d ∣ x + 2 * f := fun hh =>
        hne ((show x + 2 * f - x = 2 * f by omega) ▸ Int.dvd_sub hh hd)
      rw [show x + 2 * f = (x + f) + f by omega] at third h
      exact mk (x + f) second third hm h
    · exact mk x first second hd hm

#print axioms encodesStep_unique
#print axioms encoded_gap_admissible
#print axioms four_hits_off_pair
#print axioms offCharge_unique
#print axioms offCharge_long_avoids_half_lattice
#print axioms exists_offCharge

end Erdos650NineHit

