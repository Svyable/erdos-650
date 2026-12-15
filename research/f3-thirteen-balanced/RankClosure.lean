import RankModel
import RankSearch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Erdos650Twelve.BalancedRank

private theorem row_nodup (x : Nat → ℤ) (E F : Finset Edge) (t : Nat) :
    (actualRow x E F t).Nodup := by
  unfold actualRow pick
  apply List.Nodup.filterMap _ List.nodup_range
  intro a b p ha hb
  have aux (i : Nat) (hi : p ∈ (chosen x E F t i).map (fun z => (i,t,z))) : p.1=i := by
    cases h : chosen x E F t i <;> simp_all
    exact (congrArg Prod.fst hi).symm
  exact (aux a ha).symm.trans (aux b hb)

private def centers : List Nat := [4,5,6,7]

noncomputable def allRows (x : Nat → ℤ) (E F : Finset Edge) : List Triple :=
  centers.flatMap (actualRow x E F)

private theorem allRows_nodup (x : Nat → ℤ) (E F : Finset Edge) :
    (allRows x E F).Nodup := by
  unfold allRows
  apply List.nodup_flatMap.mpr
  constructor
  · exact fun a _ => row_nodup x E F a
  · have hn : centers.Nodup := by decide
    apply hn.imp
    intro s t hst p hs ht
    exact hst ((row_good hs).2.symm.trans (row_good ht).2)

private theorem mem_centers {t : Nat} (ht : 4≤t) (hu : t<8) : t∈centers := by
  simp [centers]
  omega

private theorem all_good {x : Nat → ℤ} {E F : Finset Edge} {p : Triple}
    (hp : p∈allRows x E F) : Good x E F p.1 p.2.1 p.2.2 := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hp
  exact (row_good h).1

private theorem aux_count (A : List Triple) (hA : A.Nodup) (B : Finset Edge)
    (p : Triple→Bool) (f : Triple→Edge)
    (hB : (A.filter p).toFinset.image f=B)
    (hi : Set.InjOn f ↑((A.filter p).toFinset)) :
    (A.filter p).length=B.card := by
  rw [← List.toFinset_card_of_nodup (hA.filter p), ← hB, Finset.card_image_of_injOn hi]

private theorem lengths {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (C : Coordinates L M R) :
    leftCount (allRows C.x E F)=E.card ∧ rightCount (allRows C.x E F)=F.card := by
  classical
  constructor
  · unfold leftCount
    apply aux_count _ (allRows_nodup C.x E F) E _ (fun p => (C.x p.1,C.x p.2.1))
    · ext e
      constructor
      · intro he
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hp,hl⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
        exact (all_good hp).2.2.2.2.2.2.2.1 (of_decide_eq_true hl)
      · rintro he
        obtain ⟨a,b⟩ := e
        obtain ⟨i,t,z,hg,hi,hix,htx⟩ := left_has_triple h C he
        refine Finset.mem_image.mpr ⟨(i,t,z),?_,by simp [hix,htx]⟩
        apply List.mem_toFinset.mpr
        apply List.mem_filter.mpr
        exact ⟨List.mem_flatMap.mpr ⟨t,mem_centers hg.2.1 hg.2.2.1,good_row C E F hg⟩,decide_eq_true hi⟩
    · intro u hu v hv hev
      simp only [SetLike.mem_coe, List.mem_toFinset, List.mem_filter] at hu hv
      have hu' := all_good hu.1
      have hv' := all_good hv.1
      have h1 := coord_inj C (i := u.1) (j := v.1) (by have := hu'.1; have := hu'.2.2.1; omega) (by have := hv'.1; have := hv'.2.2.1; omega) (congrArg Prod.fst hev)
      have h2 := coord_inj C (i := u.2.1) (j := v.2.1) (by have := hu'.2.2.1; omega) (by have := hv'.2.2.1; omega) (congrArg Prod.snd hev)
      have h3 := coord_inj C (i := u.2.2) (j := v.2.2) hu'.2.2.2.2.1 hv'.2.2.2.2.1 (by
        have ha := hu'.2.2.2.2.2.2.1
        have hb := hv'.2.2.2.2.2.2.1
        rw [h1,h2] at ha
        omega)
      exact Prod.ext h1 (Prod.ext h2 h3)
  · unfold rightCount
    apply aux_count _ (allRows_nodup C.x E F) F _ (fun p => (C.x p.2.1,C.x p.2.2))
    · ext e
      constructor
      · intro he
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hp,hl⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
        exact (all_good hp).2.2.2.2.2.2.2.2 (of_decide_eq_true hl)
      · rintro he
        obtain ⟨b,c⟩ := e
        obtain ⟨i,t,z,hg,hz,htx,hzx⟩ := right_has_triple h C he
        refine Finset.mem_image.mpr ⟨(i,t,z),?_,by simp [htx,hzx]⟩
        apply List.mem_toFinset.mpr
        apply List.mem_filter.mpr
        exact ⟨List.mem_flatMap.mpr ⟨t,mem_centers hg.2.1 hg.2.2.1,good_row C E F hg⟩,decide_eq_true hz⟩
    · intro u hu v hv hev
      simp only [SetLike.mem_coe, List.mem_toFinset, List.mem_filter] at hu hv
      have hu' := all_good hu.1
      have hv' := all_good hv.1
      have h2 := coord_inj C (i := u.2.1) (j := v.2.1) (by have := hu'.2.2.1; omega) (by have := hv'.2.2.1; omega) (congrArg Prod.fst hev)
      have h3 := coord_inj C (i := u.2.2) (j := v.2.2) hu'.2.2.2.2.1 hv'.2.2.2.2.1 (congrArg Prod.snd hev)
      have h1 := coord_inj C (i := u.1) (j := v.1) (by have := hu'.1; have := hu'.2.2.1; omega) (by have := hv'.1; have := hv'.2.2.1; omega) (by
        have ha := hu'.2.2.2.2.2.2.1
        have hb := hv'.2.2.2.2.2.2.1
        rw [h2,h3] at ha
        omega)
      exact Prod.ext h1 (Prod.ext h2 h3)

private theorem realize_of_good {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (C : Coordinates L M R) (P : List Triple)
    (hp : ∀ p∈P, Good C.x E F p.1 p.2.1 p.2.2) : Realizes C.x P := by
  refine ⟨fun p hm => (hp p hm).2.2.2.2.2.2.1,?_,?_⟩
  · intro p hpm q hqm hpl hql hEq
    obtain ⟨hp1,_,hp8,_,_,_,_,hpe,_⟩ := hp p hpm
    obtain ⟨hq1,_,hq8,_,_,_,_,hqe,_⟩ := hp q hqm
    have he := h.gap_left _ (hpe hpl) _ (hqe hql) hEq
    exact Prod.ext
      (coord_inj C (by omega) (by omega) (congrArg Prod.fst he))
      (coord_inj C (by omega) (by omega) (congrArg Prod.snd he))
  · intro p hpm q hqm hpr hqr hEq
    obtain ⟨_,_,hp8,_,hp12,_,_,_,hpe⟩ := hp p hpm
    obtain ⟨_,_,hq8,_,hq12,_,_,_,hqe⟩ := hp q hqm
    have he := h.gap_right _ (hpe hpr) _ (hqe hqr) hEq
    exact Prod.ext
      (coord_inj C (by omega) (by omega) (congrArg Prod.fst he))
      (coord_inj C hp12 hq12 (congrArg Prod.snd he))

private theorem left_bound (x : Nat → ℤ) (E F : Finset Edge) (t : Nat) :
    leftCount (actualRow x E F t) ≤ 4 := by
  let A := (actualRow x E F t).filter (fun p => decide (p.1 < 4))
  change A.length ≤ _
  rw [← List.toFinset_card_of_nodup ((row_nodup x E F t).filter _), ← Finset.card_range 4]
  apply Finset.card_le_card_of_injOn (fun p : Triple => p.1)
  · intro p hp
    exact Finset.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2)
  · intro p hp q hq h
    have hp' := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    have hq' := (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    obtain ⟨_,tp,hp'⟩ := mem_pick.mp hp'
    obtain ⟨_,tq,hq'⟩ := mem_pick.mp hq'
    change p.1=q.1 at h
    rw [h] at hp'
    exact Prod.ext h (Prod.ext (tp.trans tq.symm) (Option.some.inj (hp'.symm.trans hq')))

private theorem right_bound {L M R : Finset ℤ} (C : Coordinates L M R)
    (E F : Finset Edge) (t : Nat) :
    rightCount (actualRow C.x E F t) ≤ 4 := by
  let A := (actualRow C.x E F t).filter (fun p => decide (8 ≤ p.2.2))
  change A.length ≤ _
  rw [← List.toFinset_card_of_nodup ((row_nodup C.x E F t).filter _), ← Finset.card_range 4]
  apply Finset.card_le_card_of_injOn (fun p : Triple => p.2.2 - 8)
  · intro p hp
    have hm := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    have hz := (row_good hm).1.2.2.2.2.1
    change p.2.2-8 ∈ Finset.range 4
    exact Finset.mem_range.mpr (by omega)
  · intro p hp q hq h
    obtain ⟨hp',hp8⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨hq',hq8⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hp8' := of_decide_eq_true hp8
    have hq8' := of_decide_eq_true hq8
    obtain ⟨⟨hp1,_,hpt,_,_,_,hpe,_,_⟩,tp⟩ := row_good hp'
    obtain ⟨⟨hq1,_,hqt,_,_,_,hqe,_,_⟩,tq⟩ := row_good hq'
    change p.2.2-8=q.2.2-8 at h
    have hz : p.2.2=q.2.2 := by omega
    have ht : p.2.1=q.2.1 := tp.trans tq.symm
    rw [hz,ht] at hpe
    have hi := coord_inj C (show p.1<12 by omega) (show q.1<12 by omega) (by omega)
    exact Prod.ext hi (Prod.ext ht hz)

private theorem rows_data {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (C : Coordinates L M R) (hE : E.card=13) (hF : F.card=13) :
    let r := actualRow C.x E F
    (∀ t, 4≤t → t<8 → r t∈choices t) ∧
      leftCount (r 4)+leftCount (r 5)+leftCount (r 6)+leftCount (r 7)=13 ∧
      rightCount (r 4)+rightCount (r 5)+rightCount (r 6)+rightCount (r 7)=13 := by
  dsimp only
  let r := actualRow C.x E F
  change (∀ t, 4≤t → t<8 → r t∈choices t) ∧ _ ∧ _
  have hg : allRows C.x E F = r 4++(r 5++(r 6++r 7)) := by
    simp [allRows, centers, r]
  obtain ⟨hl,hr⟩ := lengths h C
  simp only [hg, (count_append _ _).1, (count_append _ _).2, hE, hF] at hl hr
  dsimp [r] at hl hr ⊢
  refine ⟨?_,by omega,by omega⟩
  intro t ht ht8
  have hL := left_bound C.x E F t
  have hR := right_bound C E F t
  have hL' : 1≤leftCount (actualRow C.x E F t) := by
    have h4 := left_bound C.x E F 4
    have h5 := left_bound C.x E F 5
    have h6 := left_bound C.x E F 6
    have h7 := left_bound C.x E F 7
    interval_cases t <;> omega
  have hR' : 1≤rightCount (actualRow C.x E F t) := by
    have h4 := right_bound C E F 4
    have h5 := right_bound C E F 5
    have h6 := right_bound C E F 6
    have h7 := right_bound C E F 7
    interval_cases t <;> omega
  exact List.mem_filter.mpr ⟨row_in_gen C E F t,decide_eq_true ⟨hL',hR',hL,hR⟩⟩

/-- The exact 4/4/4 obstruction reduces to the finite kernel certificate. -/
theorem balanced_false_of_search_false (hdec : search=false)
    {L M R : Finset ℤ} {E F : Finset Edge}
    (h : Geometry L M R E F) (hL : L.card=4) (hM : M.card=4) (hR : R.card=4)
    (hE : E.card=13) (hF : F.card=13) : False := by
  let C := coordinates h hL hM hR
  let r := actualRow C.x E F
  let P := r 4++r 5++r 6++r 7
  have good (p : Triple) (hm : p∈P) : Good C.x E F p.1 p.2.1 p.2.2 := by
    rw [show P=allRows C.x E F by simp [P,r,allRows,centers,List.append_assoc]] at hm
    exact all_good hm
  have hp := realize_of_good h C P good
  obtain ⟨hm, hl, hr⟩ := rows_data h C hE hF
  change (∀ t, 4≤t → t<8 → r t∈choices t) at hm
  have row_mid (t : Nat) (p : Triple) (h : p∈r t) : p.2.1=t := (row_good h).2
  have ap (A B : List Triple) (hsub : ∀ p∈A++B, p∈P)
      (hmid : ∀ p∈A, ∀ q∈B, p.2.1<q.2.1) : compatible A B=true := by
    have hmemA : ∀ p∈A, p.1<12 ∧ p.2.2<12 := by
      intro p hm
      obtain ⟨h1,_,h3,_,h5,_,_,_,_⟩ := good p (hsub p (List.mem_append.mpr (Or.inl hm)))
      exact ⟨by omega,h5⟩
    have hmemB : ∀ p∈B, p.1<12 ∧ p.2.2<12 ∧ p.2.1<12 := by
      intro p hm
      obtain ⟨h1,_,h3,_,h5,_,_,_,_⟩ := good p (hsub p (List.mem_append.mpr (Or.inr hm)))
      exact ⟨by omega,h5,by omega⟩
    exact compatible_of_realizes C.x A B C.strict hmemA hmemB hmid (realizes_subset hp hsub)
  have hAB : compatible (r 4) (r 5)=true := by
    apply ap
    · intro p h
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
    · intro p hp q hq
      rw [row_mid _ _ hp,row_mid _ _ hq]
      decide
  have hABC : compatible (r 4++r 5) (r 6)=true := by
    apply ap
    · intro p h
      exact List.mem_append.mpr (Or.inl h)
    · intro p hp q hq
      rw [row_mid _ _ hq]
      rcases List.mem_append.mp hp with hp|hp <;> rw [row_mid _ _ hp] <;> decide
  have hABCD : compatible (r 4++r 5++r 6) (r 7)=true := by
    apply ap
    · exact fun _ h => h
    · intro p hp q hq
      rw [row_mid _ _ hq]
      rcases List.mem_append.mp hp with hp|hp
      · rcases List.mem_append.mp hp with hp|hp <;> rw [row_mid _ _ hp] <;> decide
      · rw [row_mid _ _ hp]
        decide
  have htrue := search_complete (r 4) (r 5) (r 6) (r 7)
    (hm 4 (by decide) (by decide)) (hm 5 (by decide) (by decide))
    (hm 6 (by decide) (by decide)) (hm 7 (by decide) (by decide))
    hl hr hAB hABC hABCD (containsCert_impossible hp)
  exact Bool.noConfusion (hdec.symm.trans htrue)

#print axioms balanced_false_of_search_false

/-- The exact regular (4,4,4) window obstruction follows from the finite search certificate. -/
theorem balanced_window_false_of_search_false (hdec : search=false)
    {S G : Finset ℤ} {k N : ℤ}
    (h : Window S G k N) (hN : 0 < N) (hS : S.card = 13)
    (hreg : ∀ a ∈ S, a < N ∨ ¬ N ∣ k)
    (hL : (Lcut G k N).card = 4) (hM : (Mcut G k N).card = 4)
    (hR : (Rcut G k N).card = 4) : False :=
  balanced_false_of_search_false hdec (actual_geometry h hN hreg) hL hM hR
    ((cut_card h hN hreg _ (Or.inl rfl)).trans hS)
    ((cut_card h hN hreg _ (Or.inr rfl)).trans hS)

#print axioms balanced_window_false_of_search_false
end Erdos650Twelve.BalancedRank
