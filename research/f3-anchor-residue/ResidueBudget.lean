import Mathlib

open scoped BigOperators

namespace Erdos650Residue

/-- One opposite-residue orbit: half edges cannot be added without paying
for the forbidden same-residue full edges. -/
theorem pair_budget (p r : ℤ) :
    2*(p*r) ≤ p*(p-1)+r*(r-1)+(p+r) := by
  nlinarith [sq_nonneg (p-r)]

/-- Abstract finite orbit summation. Full edges have already excluded the
within-residue pairs, including the self-opposite nonzero residue class.
The integer formulation avoids division and truncation. -/
theorem joint_budget {I : Type*} [Fintype I]
    (p r : I → ℤ) (t h f b : ℤ)
    (hsize : (∑ i, (p i+r i)) = t-h)
    (hfull : 2*f+h*(h-1)+(∑ i, (p i*(p i-1)+r i*(r i-1))) ≤ t*(t-1))
    (hhalf : b ≤ ∑ i, p i*r i) :
    2*(f+b) ≤ t*(t-1)-h*(h-1)+(t-h) := by
  have hsum : 2*(∑ i, p i*r i) ≤
      (∑ i, (p i*(p i-1)+r i*(r i-1))) + ∑ i, (p i+r i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact pair_budget (p i) (r i)
  omega

/-- A half-difference pair has neither endpoint in the nonzero
self-opposite residue class (nor in the anchor residue). -/
theorem half_edge_excludes_self {a u v : ℤ}
    (hs : a ∣ u+v) (hd : ¬ a ∣ v-u) :
    (¬ a ∣ 2*u) ∧ (¬ a ∣ 2*v) := by
  constructor
  · intro hu
    apply hd
    have hh := Int.dvd_sub hs hu
    convert hh using 1
    ring
  · intro hv
    apply hd
    have hh := Int.dvd_sub hv hs
    convert hh using 1
    ring

/-- Two marks in the half-anchor residue class cannot form a
noncommensurate full-difference edge. -/
theorem full_edge_excludes_two_self {a u v : ℤ}
    (hu : a ∣ 2*u) (hv : a ∣ 2*v) :
    a ∣ 2*(v-u) := by
  have hh := Int.dvd_sub hv hu
  convert hh using 1
  ring

/-- An odd half-integral commensurate label has an off-anchor
self-opposite mark among any two consecutive multiples. -/
theorem half_mark_of_nonintegral {a b p : ℤ}
    (h2 : a ∣ 2*b) (hn : ¬ a ∣ b) (hp : b ∣ p) :
    (a ∣ 2*p ∧ ¬ a ∣ p) ∨ (a ∣ 2*(p+b) ∧ ¬ a ∣ p+b) := by
  have h2p : a ∣ 2*p := by
    obtain ⟨c,hc⟩ := h2
    obtain ⟨k,hk⟩ := hp
    refine ⟨c*k,?_⟩
    calc
      2*p = (2*b)*k := by rw [hk]; ring
      _ = a*(c*k) := by rw [hc]; ring
  by_cases h : a ∣ p
  · right
    constructor
    · have hh := Int.dvd_add h2p h2
      convert hh using 1
      ring
    · intro h'
      apply hn
      have hh := Int.dvd_sub h' h
      convert hh using 1
      ring
  · exact Or.inl ⟨h2p,h⟩

/-- Smallest-label normalization: quotient index k is at least two.
The upper bound is stated before integer division. -/
theorem comm_index_bounds {a b N M k : ℤ}
    (ha : 0<a) (hab : a≤b) (hb : b≤N)
    (hL : 3*N≤(M+1)*a) (hk : k*a=2*b) :
    2≤k ∧ 3*k≤2*(M+1) := by
  constructor
  · by_contra! h
    have hm := mul_lt_mul_of_pos_right h ha
    nlinarith only [hm,hk,hab]
  · by_contra! h
    have hm := mul_lt_mul_of_pos_right h ha
    nlinarith only [hm,hk,hb,hL]

def commCap (M h : ℕ) : ℕ :=
  if h=0 then (M+1)/3 else 2*(M+1)/3-1

def jointCap (t h : ℕ) : ℕ :=
  t*(t-1)/2 - h*(h-1)/2 + (t-h)/2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem residue_cap_table :
    ∀ (q : Fin 17) (t h : Fin 5), 14≤q.val → h.val≤t.val →
      commCap (q.val-1-t.val) h.val + jointCap t.val h.val + 1 < q.val := by
  decide

/-- Arithmetic endpoint: at most four outside marks is impossible given
the proved counting bounds. This is the finite closure, not the full
arithmetic-window adapter. -/
theorem no_four_outside {q M t h g f : ℕ}
    (hq : 14≤q ∧ q≤16) (hpart : M+t+1=q) (ht : t≤4) (hh : h≤t)
    (hg : g≤commCap M h) (hf : f≤jointCap t h) (hcount : q≤g+f+1) :
    False := by
  have hcap := residue_cap_table ⟨q,by omega⟩ ⟨t,by omega⟩ ⟨h,by omega⟩ hq.1 hh
  change commCap (q-1-t) h + jointCap t h + 1 < q at hcap
  have hM : q-1-t=M := by omega
  rw [hM] at hcap
  omega

end Erdos650Residue

#print axioms Erdos650Residue.pair_budget
#print axioms Erdos650Residue.joint_budget
#print axioms Erdos650Residue.half_edge_excludes_self
#print axioms Erdos650Residue.full_edge_excludes_two_self
#print axioms Erdos650Residue.half_mark_of_nonintegral
#print axioms Erdos650Residue.comm_index_bounds
#print axioms Erdos650Residue.residue_cap_table
#print axioms Erdos650Residue.no_four_outside
