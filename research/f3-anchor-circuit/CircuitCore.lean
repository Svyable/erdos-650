import Mathlib

namespace Erdos650Circuit

abbrev Legal (x N a p : ℕ) : Prop :=
  0 < p ∧ p < 3*N ∧ a ∣ x+p

def Matchable (x N : ℕ) (A : Finset ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (↑A : Set ℕ) ∧ ∀ a ∈ A, Legal x N a (f a)

/-- A separated matching of the complement and a matchable deletion of
each circuit member characterize *all* deficient subsets of a window. -/
theorem only_circuit {x N : ℕ} {A C G : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N)
    (hcard : C.card = G.card+1)
    (hcover : ∀ a ∈ C, ∀ p, Legal x N a p → p ∈ G)
    (hout : ∃ f : ℕ → ℕ, Set.InjOn f (↑(Finset.Icc 1 N \ C) : Set ℕ) ∧
      ∀ a ∈ Finset.Icc 1 N \ C, Legal x N a (f a) ∧ f a ∉ G)
    (hin : ∀ d ∈ C, ∃ g : ℕ → ℕ, Set.InjOn g (↑(C.erase d) : Set ℕ) ∧
      ∀ a ∈ C.erase d, Legal x N a (g a) ∧ g a ∈ G) :
    Matchable x N A ↔ ¬ C ⊆ A := by
  classical
  constructor
  · rintro ⟨f,hf,hlegal⟩ hsub
    have hmap : Set.MapsTo f (↑C : Set ℕ) (↑G : Set ℕ) := by
      intro a ha
      exact hcover a ha (f a) (hlegal a (hsub ha))
    have hi : Set.InjOn f (↑C : Set ℕ) := by
      intro a ha b hb he
      exact hf (hsub ha) (hsub hb) he
    have hh := Finset.card_le_card_of_injOn f hmap hi
    omega
  · intro hnot
    obtain ⟨d,hd,hdA⟩ : ∃ d ∈ C, d ∉ A := by
      by_contra h
      apply hnot
      intro a ha
      by_contra hna
      exact h ⟨a,ha,hna⟩
    obtain ⟨f,hfi,hfl⟩ := hout
    obtain ⟨g,hgi,hgl⟩ := hin d hd
    have hinner {a : ℕ} (ha : a ∈ A) (hc : a ∈ C) : a ∈ C.erase d := by
      apply Finset.mem_erase.mpr
      refine ⟨?_,hc⟩
      intro he
      subst a
      exact hdA ha
    have houter {a : ℕ} (ha : a ∈ A) (hc : a ∉ C) :
        a ∈ Finset.Icc 1 N \ C :=
      Finset.mem_sdiff.mpr ⟨hA ha,hc⟩
    refine ⟨fun a => if a ∈ C then g a else f a, ?_, ?_⟩
    · intro a ha b hb he
      change a ∈ A at ha
      change b ∈ A at hb
      by_cases hca : a ∈ C <;> by_cases hcb : b ∈ C
      · exact hgi (hinner ha hca) (hinner hb hcb) (by simpa [hca,hcb] using he)
      · have he' : g a = f b := by simpa [hca,hcb] using he
        exact False.elim ((hfl b (houter hb hcb)).2 (he' ▸ (hgl a (hinner ha hca)).2))
      · have he' : f a = g b := by simpa [hca,hcb] using he
        exact False.elim ((hfl a (houter ha hca)).2 (he'.symm ▸ (hgl b (hinner hb hcb)).2))
      · exact hfi (houter ha hca) (houter hb hcb) (by simpa [hca,hcb] using he)
    · intro a ha
      by_cases hc : a ∈ C
      · simpa [hc] using (hgl a (hinner ha hc)).1
      · simpa [hc] using (hfl a (houter ha hc)).1

/-- Verify injectivity with a left-inverse table, not a quadratic search. -/
theorem injOn_of_left_inverse {A : Finset ℕ} (f inv : ℕ → ℕ)
    (h : ∀ a ∈ A, inv (f a) = a) : Set.InjOn f (↑A : Set ℕ) := by
  intro a ha b hb he
  have hh := congrArg inv he
  rw [h a ha,h b hb] at hh
  exact hh

/-- If the fourth positive multiple-offset is beyond the strict right
endpoint, every legal offset is one of the first three. -/
theorem three_offsets {x L a p : ℕ} (ha : 0 < a) (hp : 0 < p)
    (hL : p < L) (hd : a ∣ x+p) (hfour : L ≤ a-x%a+3*a) :
    p = a-x%a ∨ p = a-x%a+a ∨ p = a-x%a+2*a := by
  have hrem := Nat.mod_lt x ha
  have hmod : (x%a+p)%a = 0 := by
    rw [Nat.add_mod (x%a) p a, Nat.mod_mod, ← Nat.add_mod x p a]
    exact Nat.mod_eq_zero_of_dvd hd
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hklt : k < 4 := by
    by_contra! hbad
    have hmul := Nat.mul_le_mul_left a hbad
    omega
  interval_cases k <;> simp_all <;> omega

end Erdos650Circuit

#print axioms Erdos650Circuit.only_circuit
#print axioms Erdos650Circuit.injOn_of_left_inverse
#print axioms Erdos650Circuit.three_offsets
