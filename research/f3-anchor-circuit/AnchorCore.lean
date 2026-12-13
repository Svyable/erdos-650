import Mathlib

namespace Erdos650Anchor

/-- If the gap is not half-integrally commensurate with the anchor,
a consecutive triple supplies either a full outside difference or
a half difference whose midpoint is on the anchor lattice. -/
theorem triple_split {a b p : ℤ} (h : ¬ a ∣ 2*b) :
    (¬ a ∣ p ∧ ¬ a ∣ p+b) ∨
    (¬ a ∣ p+b ∧ ¬ a ∣ p+2*b) ∨
    (¬ a ∣ p ∧ ¬ a ∣ p+2*b ∧ a ∣ p+b) := by
  have h01 (h0 : a ∣ p) (h1 : a ∣ p+b) : False := by
    have hb : a ∣ b := by
      have hh := Int.dvd_sub h1 h0
      convert hh using 1 <;> ring
    exact h (by simpa [two_mul] using Int.dvd_add hb hb)
  have h12 (h1 : a ∣ p+b) (h2 : a ∣ p+2*b) : False := by
    have hb : a ∣ b := by
      have hh := Int.dvd_sub h2 h1
      convert hh using 1 <;> ring
    exact h (by simpa [two_mul] using Int.dvd_add hb hb)
  have h02 (h0 : a ∣ p) (h2 : a ∣ p+2*b) : False := by
    apply h
    have hh := Int.dvd_sub h2 h0
    convert hh using 1 <;> ring
  by_cases h0 : a ∣ p <;> by_cases h1 : a ∣ p+b <;> by_cases h2 : a ∣ p+2*b
  all_goals first | exact False.elim (h01 h0 h1) | exact False.elim (h12 h1 h2) |
    exact False.elim (h02 h0 h2) | exact Or.inl ⟨h0,h1⟩ |
    exact Or.inr (Or.inl ⟨h1,h2⟩) | exact Or.inr (Or.inr ⟨h0,h2,h1⟩)

/-- The noncommensurate half-gap graph cannot contain a triangle. -/
theorem no_half_triangle {a u v w : ℤ} (h : ¬ a ∣ v-u)
    (huw : a ∣ u+w) (hvw : a ∣ v+w) : False := by
  apply h
  have hh := Int.dvd_sub hvw huw
  convert hh using 1 <;> ring

/-- A bound on the number of possible quotient codes for commensurate
labels when the anchor menu has M marks. -/
theorem quotient_cap {a N M k : ℕ} (ha : 0<a)
    (hcover : 3*N ≤ (M+1)*a) (hk : k*a ≤ 2*N) :
    k ≤ 2*(M+1)/3 := by
  have hlin : 3*k ≤ 2*(M+1) := by
    by_contra! h
    have hm := Nat.mul_lt_mul_of_pos_right h ha
    nlinarith only [hcover,hk,hm]
  omega

/-- The finite arithmetic consequence, with at most one aligned two-mark
exception. Full pair and half-pair charges are derived separately. -/
theorem no_dense_anchor {q M t g f h : ℕ}
    (hq : 14≤q ∧ q≤16) (hpart : M+t+1=q) (ht : t≤3)
    (hg : g≤2*(M+1)/3) (hf : f≤t*(t-1)/2) (hh : h≤t*t/4)
    (hcount : q≤g+f+h+1) : False := by
  interval_cases t <;> norm_num at * <;> omega

/-- Common-divisor phase compatibility of two first-cut marks. -/
theorem phase_compatibility {a b d c u v : ℤ}
    (ha : c-a<u ∧ u≤c) (hb : c-b<v ∧ v≤c)
    (hda : d ∣ a) (hdb : d ∣ b) (hu : a ∣ u) (hv : b ∣ v) :
    ∃ t : ℤ, v-u=d*t ∧ -b<d*t ∧ d*t<a := by
  obtain ⟨t,ht⟩ := Int.dvd_sub (dvd_trans hdb hv) (dvd_trans hda hu)
  exact ⟨t,ht,by omega,by omega⟩

end Erdos650Anchor

#print axioms Erdos650Anchor.triple_split
#print axioms Erdos650Anchor.no_half_triangle
#print axioms Erdos650Anchor.quotient_cap
#print axioms Erdos650Anchor.no_dense_anchor
#print axioms Erdos650Anchor.phase_compatibility
