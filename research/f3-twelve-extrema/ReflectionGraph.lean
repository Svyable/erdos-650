import Extremal
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Twelve

/-- Pull back the actual off-anchor cut edges along reflection about p.
Both coordinates are in the set of reflected predecessors. The
off-diagonal part is an oriented graph, not an arbitrary bipartite
graph. Each opposite pair has exactly the same positive gap. -/
def reflectionGraph (E : Finset Edge) (U : Finset ℤ) (p : ℤ) :
    Finset Edge :=
  (U ×ˢ U).filter (fun e => (e.1, 2*p-e.2) ∈ E)

theorem mem_reflectionGraph {E : Finset Edge} {U : Finset ℤ} {p x y : ℤ} :
    (x,y) ∈ reflectionGraph E U p ↔
      x ∈ U ∧ y ∈ U ∧ (x,2*p-y) ∈ E := by
  simp [reflectionGraph, and_assoc]

theorem reflectionGraph_antisymm {E : Finset Edge} {U : Finset ℤ} {p x y : ℤ}
    (hgap : ∀ e ∈ E, ∀ f ∈ E, e.2-e.1=f.2-f.1 → e=f)
    (hxy : (x,y) ∈ reflectionGraph E U p)
    (hyx : (y,x) ∈ reflectionGraph E U p) : x=y := by
  have hx := (mem_reflectionGraph.mp hxy).2.2
  have hy := (mem_reflectionGraph.mp hyx).2.2
  exact congrArg Prod.fst (hgap _ hx _ hy (by dsimp; omega))

/-- Exact capacity via a disjoint union of the graph and its transpose
after deleting diagonal entries. This avoids having to choose a
canonical missing edge for each unordered pair. -/
theorem reflectionGraph_double_capacity (E : Finset Edge) (U : Finset ℤ) (p : ℤ)
    (hgap : ∀ e ∈ E, ∀ f ∈ E, e.2-e.1=f.2-f.1 → e=f) :
    2*(reflectionGraph E U p).card ≤ U.card*U.card + U.card := by
  classical
  let H := reflectionGraph E U p
  let D := H.filter (fun e => e.1=e.2)
  let O := H.filter (fun e => e.1≠e.2)
  let T := O.image Prod.swap
  have hOD : Disjoint O D := by
    apply Finset.disjoint_left.mpr
    intro e he hd
    exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hd).2
  have hsplit : O ∪ D = H := by
    ext e
    simp only [O,D,Finset.mem_union,Finset.mem_filter]
    tauto
  have hOT : Disjoint O T := by
    apply Finset.disjoint_left.mpr
    intro e he ht
    obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp ht
    have heH := (Finset.mem_filter.mp he).1
    have hvH := (Finset.mem_filter.mp hv).1
    have hs : v = (e.2,e.1) := by
      have hh := congrArg Prod.swap heq
      rw [Prod.swap_swap] at hh
      exact hh
    have hxy : (e.1,e.2) ∈ reflectionGraph E U p := by simpa [H] using heH
    have hyx : (e.2,e.1) ∈ reflectionGraph E U p := by simpa [H,hs] using hvH
    exact (Finset.mem_filter.mp he).2 (reflectionGraph_antisymm hgap hxy hyx)
  have hUD : Disjoint (O ∪ T) D := by
    apply Finset.disjoint_left.mpr
    intro e he hd
    have heq := (Finset.mem_filter.mp hd).2
    rcases Finset.mem_union.mp he with ho | ht
    · exact (Finset.mem_filter.mp ho).2 heq
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hv).2 heq.symm
  have hTcard : T.card=O.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    simpa using congrArg Prod.swap hxy
  have hDcard : D.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e he
      exact (Finset.mem_product.mp (Finset.mem_filter.mp
        (show e ∈ reflectionGraph E U p from (Finset.mem_filter.mp he).1)).1).1
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact Prod.ext hxy (hx'.symm.trans (hxy.trans hy'))
  have hsub : O ∪ T ∪ D ⊆ U ×ˢ U := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · exact (Finset.mem_filter.mp (show e ∈ reflectionGraph E U p from
          (Finset.mem_filter.mp he).1)).1
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
        have h := Finset.mem_product.mp (Finset.mem_filter.mp
          (show v ∈ reflectionGraph E U p from (Finset.mem_filter.mp hv).1)).1
        exact Finset.mem_product.mpr ⟨h.2,h.1⟩
    · exact (Finset.mem_filter.mp (show e ∈ reflectionGraph E U p from
        (Finset.mem_filter.mp he).1)).1
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hUD,Finset.card_union_of_disjoint hOT,
    hTcard,Finset.card_product] at h
  have hsplitCard : O.card+D.card=H.card := by
    rw [← Finset.card_union_of_disjoint hOD,hsplit]
  change 2*H.card ≤ U.card*U.card+U.card
  omega

/-- Transfer the oriented graph capacity to the literal rectangle
of selected edges, provided the opposite coordinate set is exactly
the reflected predecessor set. -/
theorem reflected_rectangle_capacity (E : Finset Edge) (U V : Finset ℤ) (p : ℤ)
    (hV : V = U.image (fun x => 2*p-x))
    (hgap : ∀ e ∈ E, ∀ f ∈ E, e.2-e.1=f.2-f.1 → e=f) :
    2*(E ∩ (U ×ˢ V)).card ≤ U.card*U.card+U.card := by
  classical
  let Q := E ∩ (U ×ˢ V)
  let f : Edge → Edge := fun e => (e.1,2*p-e.2)
  have hmap : ∀ e ∈ Q, f e ∈ reflectionGraph E U p := by
    rintro ⟨x,y⟩ he
    obtain ⟨he,hxy⟩ := Finset.mem_inter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    rw [hV] at hy
    obtain ⟨z,hz,hyz⟩ := Finset.mem_image.mp hy
    apply mem_reflectionGraph.mpr
    change x ∈ U ∧ 2*p-y ∈ U ∧ (x,2*p-(2*p-y)) ∈ E
    have h₁ : 2*p-y=z := by omega
    have h₂ : 2*p-(2*p-y)=y := by omega
    exact ⟨hx,h₁.symm ▸ hz,h₂.symm ▸ he⟩
  have hi : Function.Injective f := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change x.1=y.1 at h1
    change 2*p-x.2=2*p-y.2 at h2
    exact Prod.ext h1 (by omega)
  have hcard := Finset.card_le_card_of_injOn f hmap hi.injOn
  have hb := reflectionGraph_double_capacity E U p hgap
  change 2*Q.card ≤ U.card*U.card+U.card
  omega

/-- The aligned (4,4,3) residual rectangle can hold at most six
non-anchor edges, not eight. This lemma takes the exact reflection
identity as input; proving it from the original Hall obstruction
remains a separate adapter. -/
theorem aligned_three_reflection_impossible (E : Finset Edge) (U V : Finset ℤ)
    (p : ℤ) (hU : U.card=3) (hV : V=U.image (fun x => 2*p-x))
    (hgap : ∀ e ∈ E, ∀ f ∈ E, e.2-e.1=f.2-f.1 → e=f)
    (hdemand : 8 ≤ (E ∩ (U ×ˢ V)).card) : False := by
  have h := reflected_rectangle_capacity E U V p hV hgap
  rw [hU] at h
  omega

/-- Saturated anchor rows force the reflection identity, rather than
requiring it as an independent geometric assumption. Both sets have
the same size; the row fills V and its reflected image fills U. -/
theorem reflection_identity_of_saturated_row (E : Finset Edge)
    (U V : Finset ℤ) (p : ℤ) (hcard : U.card=V.card)
    (hsat : (row E p V).card=V.card)
    (hpred : ∀ t ∈ row E p V, 2*p-t ∈ U) :
    V=U.image (fun x => 2*p-x) := by
  have hrow : row E p V = V :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hsub : V.image (fun x => 2*p-x) ⊆ U := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact hpred t (hrow.symm ▸ ht)
  have hi : Function.Injective (fun x : ℤ => 2*p-x) := by
    intro x y h
    change 2*p-x=2*p-y at h
    omega
  have heq : V.image (fun x => 2*p-x)=U := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hi]
    exact hcard.le
  ext t
  constructor
  · intro ht
    apply Finset.mem_image.mpr
    refine ⟨2*p-t,?_,by omega⟩
    rw [← heq]
    exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  · intro ht
    obtain ⟨x,hx,hxt⟩ := Finset.mem_image.mp ht
    rw [← heq] at hx
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hx
    have hyt : y=t := by omega
    exact hyt ▸ hy

/-- Direct aligned residual adapter: three anchor edges fill the
three available middle coordinates; their distinct reflections fit
the three predecessor coordinates. The actual off-anchor rectangle
cannot supply eight further gap-distinct edges. -/
theorem aligned_saturated_row_impossible (E : Finset Edge) (U V : Finset ℤ)
    (p : ℤ) (hU : U.card=3) (hV : V.card=3)
    (hsat : (row E p V).card=3)
    (hpred : ∀ t ∈ row E p V, 2*p-t ∈ U)
    (hgap : ∀ e ∈ E, ∀ f ∈ E, e.2-e.1=f.2-f.1 → e=f)
    (hdemand : 8 ≤ (E ∩ (U ×ˢ V)).card) : False :=
  aligned_three_reflection_impossible E U V p hU
    (reflection_identity_of_saturated_row E U V p (by omega) (by omega) hpred)
    hgap hdemand

/-- Dropping unique gaps admits the entire 3-by-3 rectangle. -/
theorem full_reflection_falsifier :
    let U : Finset ℤ := {0,1,2}
    let V : Finset ℤ := {8,9,10}
    ((U ×ˢ V) ∩ (U ×ˢ V)).card = 9 ∧
      V=U.image (fun x => 10-x) := by decide

#print axioms reflectionGraph_antisymm
#print axioms reflectionGraph_double_capacity
#print axioms reflected_rectangle_capacity
#print axioms aligned_three_reflection_impossible
#print axioms reflection_identity_of_saturated_row
#print axioms aligned_saturated_row_impossible
#print axioms full_reflection_falsifier

end Erdos650Twelve
