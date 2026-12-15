import Regular
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace Erdos650Twelve.Thirteen

/-- Any distinguished row leaves at most the full complementary rectangle. -/
theorem row_capacity (E : Finset Edge) (L M : Finset ℤ) (u : ℤ)
    (hu : u∈L) (hs : E⊆L ×ˢ M) :
    E.card≤(L.card-1)*M.card+(row E u M).card := by
  classical
  have hsub : E⊆(L.erase u ×ˢ M)∪({u} ×ˢ row E u M) := by
    rintro ⟨a,b⟩ he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hs he)
    by_cases h : a=u
    · subst a
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by simp,mem_row.mpr ⟨hb,he⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h,ha⟩,hb⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_product,Finset.card_erase_of_mem hu,Finset.card_singleton,Nat.one_mul] using hh

/-- The suffix above a right edge's midpoint is limited by the missing
cells of the other cut. The predecessor can be in the middle: in that
case any left row lies further left and still reflects into the right. -/
theorem suffix_of_right_edge {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.Nonempty)
    {t z : ℤ} (he : (t,z)∈F) :
    (M.filter (fun y => t≤y)).card ≤ R.card+(L.card*M.card-E.card) := by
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
  have hsub : (U∩V).image (fun y : ℤ => 2*y-u)⊆R := by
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
    · exact hs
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
  change U.card≤R.card+(L.card*M.card-E.card)
  omega

/-- At most q coordinates have an inclusive suffix of size at most q. -/
theorem suffix_eligible_card (M : Finset ℤ) (q : ℕ) :
    (M.filter (fun t => (M.filter (fun y => t≤y)).card≤q)).card≤q := by
  classical
  let U := M.filter (fun t => (M.filter (fun y => t≤y)).card≤q)
  by_cases hU : U.Nonempty
  · let t := U.min' hU
    have ht := Finset.min'_mem U hU
    have htq := (Finset.mem_filter.mp ht).2
    have hsub : U⊆M.filter (fun y => t≤y) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,Finset.min'_le U y hy⟩
    exact (Finset.card_le_card hsub).trans htq
  · have he : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    change U.card≤q
    simp [he]

/-- Quantitative reflection bound for arbitrary finite cut sizes. -/
theorem suffix_cut_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.Nonempty) :
    F.card≤(R.card+(L.card*M.card-E.card))*R.card := by
  classical
  let q := R.card+(L.card*M.card-E.card)
  let U := M.filter (fun t => (M.filter (fun y => t≤y)).card≤q)
  have hsub : F⊆U ×ˢ R := by
    rintro ⟨t,z⟩ he
    obtain ⟨ht,hz⟩ := Finset.mem_product.mp (h.right_sub he)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ht,suffix_of_right_edge h hL he⟩,hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (suffix_eligible_card M q))

/-- Reflection of the whole geometry swaps the cuts and negates coordinates;
all actual cardinalities are preserved. -/
def negCoords (A : Finset ℤ) : Finset ℤ := A.image (fun a => -a)
def revEdges (E : Finset Edge) : Finset Edge := E.image (fun e => (-e.2,-e.1))

theorem mem_negCoords {A : Finset ℤ} {a : ℤ} : a∈negCoords A ↔ -a∈A := by
  constructor
  · intro ha
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp ha
    have h' : -a=b := by omega
    rwa [h']
  · intro ha
    exact Finset.mem_image.mpr ⟨-a,ha,by simp⟩

theorem mem_revEdges {E : Finset Edge} {a b : ℤ} :
    (a,b)∈revEdges E ↔ (-b,-a)∈E := by
  constructor
  · intro ha
    obtain ⟨⟨x,y⟩,he,hh⟩ := Finset.mem_image.mp ha
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    dsimp at h1 h2
    have hn : (-b,-a)=(x,y) := Prod.ext (by omega) (by omega)
    rwa [hn]
  · intro ha
    exact Finset.mem_image.mpr ⟨(-b,-a),ha,by simp⟩

theorem negCoords_card (A : Finset ℤ) : (negCoords A).card=A.card := by
  apply Finset.card_image_of_injective
  intro a b h
  change -a = -b at h
  omega

theorem revEdges_card (E : Finset Edge) : (revEdges E).card=E.card := by
  apply Finset.card_image_of_injective
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem reverse_geometry {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) :
    Geometry (negCoords R) (negCoords M) (negCoords L) (revEdges F) (revEdges E) := by
  constructor
  · intro w hw t ht
    have := h.MR _ (mem_negCoords.mp ht) _ (mem_negCoords.mp hw)
    omega
  · intro t ht z hz
    have := h.LM _ (mem_negCoords.mp hz) _ (mem_negCoords.mp ht)
    omega
  · rintro ⟨w,t⟩ he
    obtain ⟨ht,hw⟩ := Finset.mem_product.mp (h.right_sub (mem_revEdges.mp he))
    exact Finset.mem_product.mpr ⟨mem_negCoords.mpr hw,mem_negCoords.mpr ht⟩
  · rintro ⟨t,z⟩ he
    obtain ⟨hz,ht⟩ := Finset.mem_product.mp (h.left_sub (mem_revEdges.mp he))
    exact Finset.mem_product.mpr ⟨mem_negCoords.mpr ht,mem_negCoords.mpr hz⟩
  · intro w t he
    have hp := h.pred (-t) (-w) (mem_revEdges.mp he)
    simp only [Finset.mem_union,mem_negCoords]
    rw [show -(2*t-w)=2*(-t)-(-w) by omega]
    simpa only [Finset.mem_union,or_assoc,or_comm,or_left_comm] using hp
  · intro t z he
    have hp := h.succ (-z) (-t) (mem_revEdges.mp he)
    simp only [Finset.mem_union,mem_negCoords]
    rw [show -(2*t-z)=2*(-t)-(-z) by omega]
    simpa only [Finset.mem_union,or_assoc,or_comm,or_left_comm] using hp
  · intro w t he hr
    have hh := mem_negCoords.mp hr
    rw [show -(2*t-w)=2*(-t)-(-w) by omega] at hh
    apply mem_revEdges.mpr
    have hp := h.backward (-t) (-w) (mem_revEdges.mp he) hh
    rwa [show 2*(-t)-(-w)= -(2*t-w) by omega] at hp
  · intro t z he hl
    have hh := mem_negCoords.mp hl
    rw [show -(2*t-z)=2*(-t)-(-z) by omega] at hh
    apply mem_revEdges.mpr
    have hp := h.forward (-z) (-t) (mem_revEdges.mp he) hh
    rwa [show 2*(-t)-(-z)= -(2*t-z) by omega] at hp
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    have hh := h.gap_right (-b,-a) (mem_revEdges.mp ha)
      (-d,-c) (mem_revEdges.mp hc) (by dsimp at he ⊢; omega)
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    dsimp at h1 h2
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    have hh := h.gap_left (-b,-a) (mem_revEdges.mp ha)
      (-d,-c) (mem_revEdges.mp hc) (by dsimp at he ⊢; omega)
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    dsimp at h1 h2
    exact Prod.ext (by omega) (by omega)

theorem prefix_cut_capacity {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hR : R.Nonempty) :
    E.card≤(L.card+(R.card*M.card-F.card))*L.card := by
  have hR' : (negCoords R).Nonempty := by
    obtain ⟨z,hz⟩ := hR
    exact ⟨-z,mem_negCoords.mpr (by simpa using hz)⟩
  have hh := suffix_cut_capacity (reverse_geometry h) hR'
  simpa only [negCoords_card,revEdges_card] using hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem regular_profile_certificate :
    ∀ l m r : Fin 13, l.val+m.val+r.val=12 →
    13≤l.val*m.val → 13≤m.val*r.val →
    26≤(l.val-1)*m.val+m.val*(r.val-1)+m.val+1 →
    13≤(r.val+(l.val*m.val-13))*r.val →
    13≤(l.val+(r.val*m.val-13))*l.val →
    (l.val=3 ∧ m.val=5 ∧ r.val=4) ∨ (l.val=3 ∧ m.val=6 ∧ r.val=3) ∨
    (l.val=4 ∧ m.val=4 ∧ r.val=4) ∨ (l.val=4 ∧ m.val=5 ∧ r.val=3) := by decide

/-- The new bounds eliminate the (2,7,3) and (3,7,2) profiles directly. -/
theorem regular_thirteen_profiles (l m r : ℕ)
    (hs : l+m+r=12) (h₁ : 13≤l*m) (h₂ : 13≤m*r)
    (h₃ : 26≤(l-1)*m+m*(r-1)+m+1)
    (h₄ : 13≤(r+(l*m-13))*r)
    (h₅ : 13≤(l+(r*m-13))*l) :
    (l=3 ∧ m=5 ∧ r=4) ∨ (l=3 ∧ m=6 ∧ r=3) ∨
    (l=4 ∧ m=4 ∧ r=4) ∨ (l=4 ∧ m=5 ∧ r=3) := by
  exact regular_profile_certificate ⟨l,by omega⟩ ⟨m,by omega⟩ ⟨r,by omega⟩ hs h₁ h₂ h₃ h₄ h₅

#print axioms row_capacity
#print axioms suffix_of_right_edge
#print axioms suffix_eligible_card
#print axioms suffix_cut_capacity
#print axioms mem_negCoords
#print axioms mem_revEdges
#print axioms negCoords_card
#print axioms revEdges_card
#print axioms reverse_geometry
#print axioms prefix_cut_capacity
#print axioms regular_profile_certificate
#print axioms regular_thirteen_profiles
end Erdos650Twelve.Thirteen
