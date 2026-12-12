module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Lean

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

@[expose] public section

namespace Erdos650Eleven

/-- At most one middle point can lie on both sides of the same doubled cut. -/
theorem midpoint_capacity (M : Finset ℕ) (c : ℕ) :
    (M.filter (fun t => 2*t ≤ c)).card +
      (M.filter (fun t => c ≤ 2*t)).card ≤ M.card+1 := by
  classical
  let lo := M.filter (fun t => 2*t ≤ c)
  let hi := M.filter (fun t => c ≤ 2*t)
  have hu : lo ∪ hi = M := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact (Finset.mem_filter.mp ht).1
      · exact (Finset.mem_filter.mp ht).1
    · intro ht
      by_cases hc : 2*t ≤ c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,by omega⟩)
  have hc : (lo ∩ hi).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [lo, hi, Finset.mem_inter, Finset.mem_filter] at ha hb
    omega
  have hh := Finset.card_union_add_card_inter lo hi
  rw [hu] at hh
  change lo.card + hi.card ≤ M.card+1
  omega

/-- Two extreme rows in consecutive cut maps share at most one middle point.
All hypotheses describe actual finite edge sets; no Hall or analytic premise. -/
theorem cut_capacity (E1 E2 : Finset (ℕ × ℕ)) (L M R : Finset ℕ)
    (ell rho : ℕ) (hl : ell ∈ L) (hr : rho ∈ R)
    (hE1 : E1 ⊆ L ×ˢ M) (hE2 : E2 ⊆ M ×ˢ R)
    (hLow : ∀ t, (ell,t) ∈ E1 → 2*t ≤ ell+rho)
    (hHigh : ∀ t, (t,rho) ∈ E2 → ell+rho ≤ 2*t) :
    E1.card+E2.card ≤
      (L.card-1)*M.card+M.card*(R.card-1)+M.card+1 := by
  classical
  let lo := M.filter (fun t => 2*t ≤ ell+rho)
  let hi := M.filter (fun t => ell+rho ≤ 2*t)
  have hsub1 : E1 ⊆ (L.erase ell ×ˢ M) ∪ ({ell} ×ˢ lo) := by
    intro z hz
    obtain ⟨hw,ht⟩ := Finset.mem_product.mp (hE1 hz)
    by_cases he : z.1=ell
    · apply Finset.mem_union_right
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton.mpr he,Finset.mem_filter.mpr ⟨ht,?_⟩⟩
      apply hLow z.2
      simpa only [← he, Prod.mk.eta] using hz
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨he,hw⟩,ht⟩)
  have hsub2 : E2 ⊆ (M ×ˢ R.erase rho) ∪ (hi ×ˢ {rho}) := by
    intro z hz
    obtain ⟨ht,hw⟩ := Finset.mem_product.mp (hE2 hz)
    by_cases he : z.2=rho
    · apply Finset.mem_union_right
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨ht,?_⟩,Finset.mem_singleton.mpr he⟩
      apply hHigh z.1
      simpa only [← he, Prod.mk.eta] using hz
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨ht,Finset.mem_erase.mpr ⟨he,hw⟩⟩)
  have h1 := (Finset.card_le_card hsub1).trans
    (Finset.card_union_le (L.erase ell ×ˢ M) ({ell} ×ˢ lo))
  have h2 := (Finset.card_le_card hsub2).trans
    (Finset.card_union_le (M ×ˢ R.erase rho) (hi ×ˢ {rho}))
  simp only [Finset.card_product, Finset.card_singleton, Nat.one_mul,
    Finset.card_erase_of_mem hl] at h1
  simp only [Finset.card_product, Finset.card_singleton, Nat.mul_one,
    Finset.card_erase_of_mem hr] at h2
  have hm := midpoint_capacity M (ell+rho)
  change lo.card+hi.card ≤ M.card+1 at hm
  omega

/-- The complete eleven-element deficiency table from separate cut capacities. -/
theorem deficiency_profiles (l m r : ℕ) (hsum : l+m+r=10)
    (hfirst : 11 ≤ l*m) (hsecond : 10 ≤ m*r) :
    (l=2 ∧ m=6 ∧ r=2) ∨ (l=3 ∧ m=4 ∧ r=3) ∨
      (l=3 ∧ m=5 ∧ r=2) := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
      m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

/-- The two extreme rows exclude all eleven-element deficient profiles. -/
theorem regular_deficiency_impossible (l m r : ℕ) (hsum : l+m+r=10)
    (hfirst : 11 ≤ l*m) (hsecond : 10 ≤ m*r)
    (hcut : 22 ≤ (l-1)*m+m*(r-1)+m+1) : False := by
  rcases deficiency_profiles l m r hsum hfirst hsecond with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega

/-- Abstract pair counts alone permit the eleven-element obstruction. -/
theorem separate_capacity_falsifier :
    11 ≤ 3*4 ∧ 11 ≤ 4*3 ∧ 3+4+3=10 ∧
      ¬ (22 ≤ (3-1)*4+4*(3-1)+4+1) := by decide

/-- The exception is substantive: the successor can equal the open endpoint. -/
theorem strict_endpoint_control :
    2 ∣ 4 ∧ 6=4+2 ∧ 8=6+2 ∧ 8=2+3*2 ∧ ¬ (8<2+3*2) := by decide

#print axioms midpoint_capacity
#print axioms cut_capacity
#print axioms deficiency_profiles
#print axioms regular_deficiency_impossible
#print axioms separate_capacity_falsifier
#print axioms strict_endpoint_control

end Erdos650Eleven
