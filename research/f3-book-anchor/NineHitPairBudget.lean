import Lean

set_option autoImplicit false

namespace Erdos650NineHit

/-- Cross-band pairs among the exterior marks. -/
def exteriorPairs (l m r : Nat) : Nat := l*m + l*r + m*r

/-- Capacity of triples with one anchor and two exterior marks.
When the half-step exception is present, its exterior center is unavailable
to these triples; it is still counted among the exterior pairs. -/
def twoExteriorCapacity (l m r half : Nat) : Nat :=
  min l r + min (m-half) (2*l) + min (m-half) (2*r)

private theorem six_mark_table :
    ∀ l m r : Fin 7,
      l.val + m.val + r.val ≤ 6 →
      let c := exteriorPairs l.val m.val r.val
      let s := twoExteriorCapacity l.val m.val r.val 0
      let t := twoExteriorCapacity l.val m.val r.val 1
      (c + 2*s < 24 ∨ (l.val = 2 ∧ m.val = 2 ∧ r.val = 2 ∧ c = 12 ∧ s = 6)) ∧
      (m.val = 0 ∨ c + 2*t < 21 ∨
        (((l.val = 1 ∧ r.val = 2) ∨ (l.val = 2 ∧ r.val = 1)) ∧
          m.val = 3 ∧ c = 11 ∧ t = 5)) := by
  decide +kernel

/-- Nine is a cap on the pure rows at the pair-accounting seam. The only
way to hit it is to spend every pair and saturate one of the three specified
exterior profiles. Here x and y count ordinary triples with respectively two
and three exterior marks; half and full record the two exceptional steps.

This theorem does not assume the seam follows from a particular window:
the geometric derivation of the three budget hypotheses is separate. -/
theorem nine_hit_pair_budget {l m r x y half full : Nat}
    (hmarks : l + m + r ≤ 6)
    (hhalf : half ≤ 1) (hfull : full ≤ 1) (hcenter : half ≤ m)
    (htwo : x ≤ twoExteriorCapacity l m r half)
    (hpairs : x + 3*y ≤ exteriorPairs l m r) :
    x + y + half + full ≤ 9 ∧
    (x + y + half + full = 9 →
      full = 1 ∧ y = 2 ∧
      ((half = 0 ∧ l = 2 ∧ m = 2 ∧ r = 2 ∧ x = 6) ∨
       (half = 1 ∧ ((l = 1 ∧ r = 2) ∨ (l = 2 ∧ r = 1)) ∧ m = 3 ∧ x = 5))) := by
  have ht := six_mark_table ⟨l, by omega⟩ ⟨m, by omega⟩ ⟨r, by omega⟩ hmarks
  change
    (exteriorPairs l m r + 2 * twoExteriorCapacity l m r 0 < 24 ∨
      (l = 2 ∧ m = 2 ∧ r = 2 ∧ exteriorPairs l m r = 12 ∧
        twoExteriorCapacity l m r 0 = 6)) ∧
    (m = 0 ∨ exteriorPairs l m r + 2 * twoExteriorCapacity l m r 1 < 21 ∨
      (((l = 1 ∧ r = 2) ∨ (l = 2 ∧ r = 1)) ∧ m = 3 ∧
        exteriorPairs l m r = 11 ∧ twoExteriorCapacity l m r 1 = 5)) at ht
  obtain h | h : half = 0 ∨ half = 1 := by omega
  · subst half
    rcases ht.1 with hsmall | ⟨hl, hm, hr, hc, hs⟩
    · omega
    · omega
  · subst half
    rcases ht.2 with hz | hsmall | ⟨hshape, hm, hc, hs⟩
    · omega
    · omega
    · omega

/-- Keeping the outer-pair ledger separate cuts both half-step equality
profiles. In those profiles the two all-exterior triples already spend
every outer pair; the remaining two-exterior rows would need one more. -/
theorem nine_hit_outer_pair_cut {l m r x y half full outer : Nat}
    (hmarks : l + m + r ≤ 6)
    (hhalf : half ≤ 1) (hfull : full ≤ 1) (hcenter : half ≤ m)
    (htwo : x ≤ twoExteriorCapacity l m r half)
    (hpairs : x + 3*y ≤ exteriorPairs l m r)
    (hsplit : x ≤ outer + min (m-half) (2*l) + min (m-half) (2*r))
    (houter : outer + y ≤ l*r) :
    x + y + half + full ≤ 9 ∧
    (x + y + half + full = 9 →
      half = 0 ∧ full = 1 ∧ l = 2 ∧ m = 2 ∧ r = 2 ∧
        x = 6 ∧ y = 2 ∧ outer = 2) := by
  obtain ⟨hcap, heq⟩ := nine_hit_pair_budget hmarks hhalf hfull hcenter htwo hpairs
  refine ⟨hcap, fun h9 => ?_⟩
  obtain ⟨hfull', hy, hprofile⟩ := heq h9
  rcases hprofile with ⟨hh, hl, hm, hr, hx⟩ | ⟨hh, hshape, hm, hx⟩
  · subst l; subst m; subst r; subst half
    simp at hsplit houter
    omega
  · rcases hshape with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      subst l <;> subst m <;> subst r <;> subst half <;>
      simp at hsplit houter <;> omega

/-- In the last ledger shape, the two anchor-centered exterior pairs
form one matching, and the two all-exterior triples use its complement.
The difference of the two crossed steps equals the difference of the
anchor centers. Equal centers give duplicate steps; different anchor
centers are too far apart for two pure steps. -/
theorem nine_hit_crossed_matching_impossible
    {N f a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Int}
    (hwidth : 3*N ≤ 10*f) (hf : 0 < f)
    (hdiag₁ : a₁+b₁ = 2*c₁) (hdiag₂ : a₂+b₂ = 2*c₂)
    (hcross₁ : b₂-a₁ = 2*d₁) (hcross₂ : b₁-a₂ = 2*d₂)
    (hcenters : c₁ = c₂ ∨ c₁+f ≤ c₂ ∨ c₂+f ≤ c₁)
    (hne : d₁ ≠ d₂)
    (hsteps : 3*N ≤ 4*d₁ ∧ d₁ ≤ N ∧ 3*N ≤ 4*d₂ ∧ d₂ ≤ N) :
    False := by
  omega

/-- Arithmetic endpoint once the exterior rectangle is ruled out.
The final hypothesis is the explicit window-to-ledger bridge. -/
theorem nine_hit_eight_cap {l m r x y half full outer : Nat}
    (hmarks : l + m + r ≤ 6)
    (hhalf : half ≤ 1) (hfull : full ≤ 1) (hcenter : half ≤ m)
    (htwo : x ≤ twoExteriorCapacity l m r half)
    (hpairs : x + 3*y ≤ exteriorPairs l m r)
    (hsplit : x ≤ outer + min (m-half) (2*l) + min (m-half) (2*r))
    (houter : outer + y ≤ l*r)
    (hnorect : ¬ (l = 2 ∧ r = 2 ∧ y = 2 ∧ outer = 2)) :
    x + y + half + full ≤ 8 := by
  obtain ⟨hcap, heq⟩ :=
    nine_hit_outer_pair_cut hmarks hhalf hfull hcenter htwo hpairs hsplit houter
  have hne : x + y + half + full ≠ 9 := by
    intro h
    obtain ⟨_, _, hl, _, hr, _, hy, ho⟩ := heq h
    exact hnorect ⟨hl, hr, hy, ho⟩
  omega

/-- A pure step with integral doubled ratio to a nine-hit anchor must
be either 5/2 or 3 times the anchor step. -/
theorem nine_hit_doubled_ratio {N f d k : Nat}
    (hlo : 8*f < 3*N) (hhi : 3*N ≤ 10*f)
    (hpure : 3*N ≤ 4*d) (hd : d ≤ N) (hratio : 2*d = k*f) :
    k = 5 ∨ k = 6 := by
  have hkl : 5 ≤ k := by
    by_cases h : 5 ≤ k
    · exact h
    · have hmul := Nat.mul_le_mul_right f (show k ≤ 4 by omega)
      omega
  have hkh : k ≤ 6 := by
    by_cases h : k ≤ 6
    · exact h
    · have hmul := Nat.mul_le_mul_right f (show 7 ≤ k by omega)
      omega
  omega

/-- Anchor midpoint spacing makes the exterior-endpoint relation a
matching: after fixing either outer endpoint, different anchor midpoints
would force two pure steps at least f apart. -/
theorem pure_steps_cannot_differ_by_anchor_stride {N f d₁ d₂ t : Nat}
    (hf : 0 < f) (hhi : 3*N ≤ 10*f) (h₁ : 3*N ≤ 4*d₁) (h₂ : d₂ ≤ N)
    (ht : 0 < t) (hgap : d₂ = d₁ + t*f) : False := by
  have hmul := Nat.mul_le_mul_right f (show 1 ≤ t by omega)
  omega

/-- A sixteen-label obstruction with this certified pure-row accounting
has at least seven labels not counted as pure. -/
theorem sixteen_needs_seven_nonpure {l m r x y half full bad : Nat}
    (hmarks : l + m + r ≤ 6)
    (hhalf : half ≤ 1) (hfull : full ≤ 1) (hcenter : half ≤ m)
    (htwo : x ≤ twoExteriorCapacity l m r half)
    (hpairs : x + 3*y ≤ exteriorPairs l m r)
    (hlabels : 16 ≤ x + y + half + full + bad) : 7 ≤ bad := by
  have hcap := (nine_hit_pair_budget hmarks hhalf hfull hcenter htwo hpairs).1
  omega

-- All three cap-nine patterns really attain nine in the relaxed ledger.
-- These are accounting controls, not realizations in an arithmetic window.
example : 6 ≤ twoExteriorCapacity 2 2 2 0 ∧ 6 + 3*2 ≤ exteriorPairs 2 2 2 := by decide
example : 5 ≤ twoExteriorCapacity 1 3 2 1 ∧ 5 + 3*2 ≤ exteriorPairs 1 3 2 := by decide
example : 5 ≤ twoExteriorCapacity 2 3 1 1 ∧ 5 + 3*2 ≤ exteriorPairs 2 3 1 := by decide

#print axioms nine_hit_pair_budget
#print axioms nine_hit_outer_pair_cut
#print axioms nine_hit_crossed_matching_impossible
#print axioms nine_hit_eight_cap
#print axioms nine_hit_doubled_ratio
#print axioms pure_steps_cannot_differ_by_anchor_stride
#print axioms sixteen_needs_seven_nonpure

end Erdos650NineHit
