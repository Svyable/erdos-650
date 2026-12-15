import DeficitReflection
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-! An endpoint-sensitive refinement of the cross-cut reflection bound. -/

namespace Erdos650Twelve.Thirteen

/-- A right-edge partner bounds the opposite suffix by its own suffix,
not by the entire right strip. This preserves the position of the endpoint. -/
theorem suffixRank_of_right_edge {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.Nonempty)
    {t z : ℤ} (he : (t,z)∈F) :
    (M.filter (fun y => t≤y)).card ≤ (R.filter (fun y => z≤y)).card+(L.card*M.card-E.card) := by
  classical
  obtain ⟨ht,hz⟩ := Finset.mem_product.mp (h.right_sub he)
  have hp := h.pred t z he
  have htz := h.MR t ht z hz
  obtain ⟨u,hu,hu'⟩ : ∃ u∈L,u≤2*t-z := by
    rcases Finset.mem_union.mp hp with hp|hp
    · rcases Finset.mem_union.mp hp with hp|hp
      · exact ⟨_,hp,le_rfl⟩
      · obtain ⟨u,hu⟩ := hL
        exact ⟨u,hu,(h.LM u hu _ hp).le⟩
    · have hh := h.MR t ht _ hp
      omega
  let U := M.filter (fun y => t≤y)
  let V := row E u M
  have hsub : (U∩V).image (fun y : ℤ => 2*y-u)⊆R.filter (fun v => z≤v) := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hyU,hyV⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyM,hyge⟩ := Finset.mem_filter.mp hyU
    obtain ⟨_,hyE⟩ := mem_row.mp hyV
    have hs := h.succ u y hyE
    rcases Finset.mem_union.mp hs with hs|hs
    · rcases Finset.mem_union.mp hs with hs|hs
      · have h1 := h.LM _ hs t ht
        omega
      · have h1 := h.MR _ hs z hz
        omega
    · exact Finset.mem_filter.mpr ⟨hs,by omega⟩
  have hi : Function.Injective (fun y : ℤ => 2*y-u) := by
    intro a b he'
    change 2*a-u=2*b-u at he'
    omega
  have hcap := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi] at hcap
  have hun : U∪V⊆M := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have huc := Finset.card_le_card hun
  have hc := Finset.card_union_add_card_inter U V
  have hrow := row_capacity E L M u hu h.left_sub
  change E.card≤(L.card-1)*M.card+V.card at hrow
  have hprod := Finset.card_le_card h.left_sub
  rw [Finset.card_product] at hprod
  have hl := Finset.card_pos.mpr hL
  have hident : L.card*M.card=(L.card-1)*M.card+M.card := by
    calc
      L.card*M.card = (L.card-1+1)*M.card :=
        congrArg (fun v => v*M.card) (Nat.sub_add_cancel hl).symm
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  change U.card≤(R.filter (fun v => z≤v)).card+(L.card*M.card-E.card)
  omega


/-- Descending rank, starting at one for a maximal element. -/
def suffixRank (A : Finset ℤ) (a : ℤ) : ℕ :=
  (A.filter (fun x => a≤x)).card

theorem suffixRank_mem {A : Finset ℤ} {a : ℤ} (ha : a∈A) :
    suffixRank A a ∈ Finset.Icc 1 A.card := by
  apply Finset.mem_Icc.mpr
  exact ⟨Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl⟩⟩,
    Finset.card_le_card (Finset.filter_subset _ _)⟩

theorem suffixRank_injOn (A : Finset ℤ) : Set.InjOn (suffixRank A) (A : Set ℤ) := by
  intro a ha b hb he
  have aux (u v : ℤ) (hu : u ∈ A) (hlt : u<v) : suffixRank A v < suffixRank A u := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hxA,hvx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxA,hlt.le.trans hvx⟩
    · intro hn
      have hh : u∈A.filter (fun x => u≤x) := Finset.mem_filter.mpr ⟨hu,le_rfl⟩
      rw [← hn] at hh
      exact (not_le_of_gt hlt) (Finset.mem_filter.mp hh).2
  rcases lt_trichotomy a b with hlt|hEq|hgt
  · exact False.elim ((ne_of_gt (aux a b ha hlt)) he)
  · exact hEq
  · exact False.elim ((ne_of_lt (aux b a hb hgt)) he)

/-- The finite rectangle trimmed by the endpoint-sensitive suffix inequality. -/
def ferrersCount (m r d : ℕ) : ℕ :=
  (((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 r)).filter
    (fun e : ℕ×ℕ => e.1≤e.2+d)).card

/-- Every right edge injects into the same finite Ferrers rectangle. -/
theorem suffix_ferrers_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.Nonempty) :
    F.card≤ferrersCount M.card R.card (L.card*M.card-E.card) := by
  unfold ferrersCount
  apply Finset.card_le_card_of_injOn (fun e : Edge => (suffixRank M e.1,suffixRank R e.2))
  · rintro ⟨t,z⟩ he
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp (h.right_sub he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨suffixRank_mem ht,suffixRank_mem hz⟩,
      suffixRank_of_right_edge h hL he⟩
  · rintro ⟨t,z⟩ he ⟨t',z'⟩ he' heq
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp (h.right_sub he)
    obtain ⟨ht',hz'⟩ := Finset.mem_product.mp (h.right_sub he')
    exact Prod.ext (suffixRank_injOn M ht ht' (congrArg Prod.fst heq))
      (suffixRank_injOn R hz hz' (congrArg Prod.snd heq))

theorem prefix_ferrers_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hR : R.Nonempty) :
    E.card≤ferrersCount M.card L.card (R.card*M.card-F.card) := by
  have hR' : (negCoords R).Nonempty := by
    obtain ⟨z,hz⟩ := hR
    exact ⟨-z,mem_negCoords.mpr (by simpa using hz)⟩
  simpa only [negCoords_card,revEdges_card] using suffix_ferrers_capacity (reverse_geometry h) hR'

/-- The ordered rectangle count has a one-dimensional exact formula. -/
theorem ferrersCount_eq_sum (m r d : ℕ) :
    ferrersCount m r d = ∑ j ∈ Finset.Icc 1 r, min m (j+d) := by
  let T : Finset (ℕ×ℕ) := ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 r)).filter
    (fun e : ℕ×ℕ => e.1≤e.2+d)
  have hm : Set.MapsTo Prod.snd (T : Set (ℕ×ℕ)) (Finset.Icc 1 r : Set ℕ) := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  change T.card = _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro j hj
  have hs : T.filter (fun p => p.2=j) = (Finset.Icc 1 (min m (j+d))) ×ˢ {j} := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨he, rfl⟩ := Finset.mem_filter.mp h
      obtain ⟨he,hbd⟩ := Finset.mem_filter.mp he
      obtain ⟨ha,_⟩ := Finset.mem_product.mp he
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁,le_min ha₂ hbd⟩,by simp⟩
    · intro h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      obtain rfl := Finset.mem_singleton.mp hb
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁,(le_min_iff.mp ha₂).1⟩,hj⟩,
          (le_min_iff.mp ha₂).2⟩,rfl⟩
  rw [hs,Finset.card_product,Finset.card_singleton,Nat.mul_one,Nat.card_Icc]
  omega

#print axioms ferrersCount_eq_sum
#print axioms suffixRank_of_right_edge
#print axioms suffixRank_mem
#print axioms suffixRank_injOn
#print axioms suffix_ferrers_capacity
#print axioms prefix_ferrers_capacity
end Erdos650Twelve.Thirteen
