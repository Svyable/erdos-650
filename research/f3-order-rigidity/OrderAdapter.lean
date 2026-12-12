import OrderRigidity
import ActualBridge

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Erdos650OrderRigidity
open Finset Erdos650CrossedRow Erdos650TenEndpoint
open scoped BigOperators

private def row (B : Finset ℤ) (P : Finset (ℤ × ℤ)) (a : ℤ) : Finset ℤ :=
  B.filter fun y => (a,y)∈P

private theorem sorted_three (A : Finset ℤ) (hA : A.card=3) :
    ∃ a b c : ℤ, a<b ∧ b<c ∧ A={a,b,c} := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hA
  have ho : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨
      (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by omega
  rcases ho with h|h|h|h|h|h
  · exact ⟨a,b,c,h.1,h.2,he⟩
  · refine ⟨a,c,b,h.1,h.2,?_⟩
    rw [he]; ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · refine ⟨b,a,c,h.1,h.2,?_⟩
    rw [he]; ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · refine ⟨b,c,a,h.1,h.2,?_⟩
    rw [he]; ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · refine ⟨c,a,b,h.1,h.2,?_⟩
    rw [he]; ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · refine ⟨c,b,a,h.1,h.2,?_⟩
    rw [he]; ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

private theorem miss_one (B : Finset ℤ) (P : Finset (ℤ × ℤ)) (a : ℤ)
    (hB : B.card=4) (hr : (row B P a).card=3) :
    ∃ u∈B, ∀ y∈B, ((a,y)∈P ↔ y≠u) := by
  classical
  have hsub : row B P a ⊆ B := Finset.filter_subset _ _
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (show (B \ row B P a).card=1 by omega)
  have hum : u∈B \ row B P a := by rw [hu]; simp
  refine ⟨u,(Finset.mem_sdiff.mp hum).1,?_⟩
  intro y hy
  have he : y∈B \ row B P a ↔ y=u := by rw [hu]; simp
  simp only [Finset.mem_sdiff,row,Finset.mem_filter,hy,true_and] at he
  tauto

private theorem missing_distinct (B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (a b u v : ℤ) (hab : a≠b) (hC : C.card=4) (ha : (row B P a).card=3)
    (hu : ∀ y∈B, ((a,y)∈P ↔ y≠u))
    (hv : ∀ y∈B, ((b,y)∈P ↔ y≠v))
    (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    u≠v := by
  intro h
  subst v
  have he : row B P a=row B P b := by
    ext y
    simp only [row,Finset.mem_filter]
    constructor
    · rintro ⟨hy,hya⟩
      exact ⟨hy,(hv y hy).mpr ((hu y hy).mp hya)⟩
    · rintro ⟨hy,hyb⟩
      exact ⟨hy,(hu y hy).mpr ((hv y hy).mp hyb)⟩
  have hh := common_column_capacity B C P hsum hdiff a b hab
  change 2*(row B P a ∩ row B P b).card≤C.card at hh
  rw [← he,Finset.inter_self] at hh
  omega

private theorem rect_from_missing (B : Finset ℤ) (P : Finset (ℤ × ℤ))
    (a b u v t w : ℤ) (ht : t∈B) (hw : w∈B)
    (htu : t≠u) (htv : t≠v) (hwu : w≠u) (hwv : w≠v)
    (hu : ∀ y∈B, ((a,y)∈P ↔ y≠u))
    (hv : ∀ y∈B, ((b,y)∈P ↔ y≠v)) :
    ({a,b}:Finset ℤ) ×ˢ ({t,w}:Finset ℤ)⊆P := by
  intro p hp
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · rw [hx,hy]; exact (hu t ht).mpr htu
  · rw [hx,hy]; exact (hu w hw).mpr hwu
  · rw [hx,hy]; exact (hv t ht).mpr htv
  · rw [hx,hy]; exact (hv w hw).mpr hwv

theorem grid_three_four_four_eight (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hA : A.card=3) (hB : B.card=4) (hC : C.card=4)
    (hsub : P⊆A ×ˢ B) (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    P.card≤8 := by
  classical
  by_contra! hbad
  obtain ⟨a,b,c,hab,hbc,he⟩ := sorted_three A hA
  have hac := hab.trans hbc
  have h1 := grid_row_budget A B C P hsub hsum hdiff a b (ne_of_lt hab)
  have h2 := grid_row_budget A B C P hsub hsum hdiff a c (ne_of_lt hac)
  have h3 := grid_row_budget A B C P hsub hsum hdiff b c (ne_of_lt hbc)
  change 2*((row B P a).card+(row B P b).card)≤C.card+2*B.card at h1
  change 2*((row B P a).card+(row B P c).card)≤C.card+2*B.card at h2
  change 2*((row B P b).card+(row B P c).card)≤C.card+2*B.card at h3
  have htotal := grid_card_le_rows A B P hsub
  change P.card≤∑ x∈A,(row B P x).card at htotal
  rw [he] at htotal
  simp [ne_of_lt hab,ne_of_lt hac,ne_of_lt hbc] at htotal
  have ha : (row B P a).card=3 := by omega
  have hb : (row B P b).card=3 := by omega
  have hc : (row B P c).card=3 := by omega
  obtain ⟨u,huB,hu⟩ := miss_one B P a hB ha
  obtain ⟨v,hvB,hv⟩ := miss_one B P b hB hb
  obtain ⟨w,hwB,hw⟩ := miss_one B P c hB hc
  have huv := missing_distinct B C P a b u v (ne_of_lt hab) hC ha hu hv hsum hdiff
  have huw := missing_distinct B C P a c u w (ne_of_lt hac) hC ha hu hw hsum hdiff
  have hvw := missing_distinct B C P b c v w (ne_of_lt hbc) hC hb hv hw hsum hdiff
  have hm : ({u,v,w}:Finset ℤ)⊆B := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hn : ({u,v,w}:Finset ℤ).card=3 := by simp [huv,huw,hvw]
  have hsize := Finset.card_sdiff_add_card_eq_card hm
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0<(B \ {u,v,w}).card by omega)
  obtain ⟨htB,htm⟩ := Finset.mem_sdiff.mp ht
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at htm
  exact three_rectangles_impossible C P a b c u v w t hab hbc huv hvw
    htm.1 htm.2.1 htm.2.2 hC
    (rect_from_missing B P a b u v t w htB hwB htm.1 htm.2.1 huw.symm hvw.symm hu hv)
    (rect_from_missing B P a c u w t v htB hvB htm.1 htm.2.2 huv.symm hvw hu hw)
    (rect_from_missing B P b c v w t u htB huB htm.2.1 htm.2.2 huv huw hv hw)
    hsum hdiff

private theorem two_cells_with_missing (B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (a b t : ℤ) (hab : a≠b) (_htB : t∈B) (hC : C.card=3)
    (hb : (row B P b).card=2) (ht : ∀ y∈B, ((a,y)∈P ↔ y≠t))
    (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    ∃ u∈B, u≠t ∧ row B P b={t,u} ∧ (a,u)∈P ∧ (b,u)∈P ∧ (b,t)∈P := by
  classical
  have hcap := common_column_capacity B C P hsum hdiff a b hab
  change 2*(row B P a ∩ row B P b).card≤C.card at hcap
  have htb : t∈row B P b := by
    by_contra hnot
    have hsub : row B P b⊆row B P a ∩ row B P b := by
      intro y hy
      obtain ⟨hyB,hyP⟩ := Finset.mem_filter.mp hy
      have hne : y≠t := fun he => hnot (he ▸ hy)
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hyB,(ht y hyB).mpr hne⟩,hy⟩
    have hle := Finset.card_le_card hsub
    omega
  have hcard := Finset.card_erase_of_mem htb
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp
    (show ((row B P b).erase t).card=1 by omega)
  have hu' : u∈(row B P b).erase t := by rw [hu]; simp
  obtain ⟨hut,hub⟩ := Finset.mem_erase.mp hu'
  obtain ⟨huB,huP⟩ := Finset.mem_filter.mp hub
  have he : row B P b={t,u} := by
    have hi := Finset.insert_erase htb
    rw [hu] at hi
    exact hi.symm
  exact ⟨u,huB,hut,he,(ht u huB).mpr hut,huP,(Finset.mem_filter.mp htb).2⟩

private theorem star_columns_distinct (B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (b c t u v : ℤ) (hbc : b≠c) (hut : u≠t) (hC : C.card=3)
    (hb : row B P b={t,u}) (hc : row B P c={t,v})
    (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    u≠v := by
  intro he
  subst v
  have hcap := common_column_capacity B C P hsum hdiff b c hbc
  change 2*(row B P b ∩ row B P c).card≤C.card at hcap
  rw [hb,hc,Finset.inter_self,Finset.card_pair hut.symm] at hcap
  omega

theorem grid_four_four_three_eight (A B C : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hA : A.card=4) (hB : B.card=4) (hC : C.card=3)
    (hsub : P⊆A ×ˢ B) (hsum : ∀ p∈P,p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ => p.1-p.2) (P : Set (ℤ × ℤ))) :
    P.card≤8 := by
  classical
  by_contra! hbad
  have hr (a : ℤ) : (row B P a).card≤3 := by
    have hh := grid_row_cap B C P hsum a
    change (row B P a).card≤C.card at hh
    omega
  have htotal := grid_card_le_rows A B P hsub
  change P.card≤∑ x∈A,(row B P x).card at htotal
  have hex : ∃ a∈A,(row B P a).card=3 := by
    by_contra! hn
    have hle : (∑ a∈A,(row B P a).card)≤A.card*2 := by
      calc
        _ ≤ ∑ _a∈A,2 := Finset.sum_le_sum (fun a ha => by have := hr a; have := hn a ha; omega)
        _ = _ := by simp
    omega
  obtain ⟨a,haA,ha⟩ := hex
  have hcard := Finset.card_erase_of_mem haA
  obtain ⟨b,c,d,hbc,hbd,hcd,he⟩ := Finset.card_eq_three.mp (show (A.erase a).card=3 by omega)
  have hbA : b∈A.erase a := by rw [he]; simp
  have hcA : c∈A.erase a := by rw [he]; simp
  have hdA : d∈A.erase a := by rw [he]; simp
  have hab := (Finset.mem_erase.mp hbA).1.symm
  have hac := (Finset.mem_erase.mp hcA).1.symm
  have had := (Finset.mem_erase.mp hdA).1.symm
  have h1 := grid_row_budget A B C P hsub hsum hdiff a b hab
  have h2 := grid_row_budget A B C P hsub hsum hdiff a c hac
  have h3 := grid_row_budget A B C P hsub hsum hdiff a d had
  change 2*((row B P a).card+(row B P b).card)≤C.card+2*B.card at h1
  change 2*((row B P a).card+(row B P c).card)≤C.card+2*B.card at h2
  change 2*((row B P a).card+(row B P d).card)≤C.card+2*B.card at h3
  have hs := Finset.sum_erase_add (s:=A) (fun x => (row B P x).card) haA
  rw [he] at hs
  simp [hbc,hbd,hcd] at hs
  have hb : (row B P b).card=2 := by omega
  have hc : (row B P c).card=2 := by omega
  have hd : (row B P d).card=2 := by omega
  obtain ⟨t,htB,ht⟩ := miss_one B P a hB ha
  obtain ⟨u,huB,hut,hu,hau,hbu,hbt⟩ :=
    two_cells_with_missing B C P a b t hab htB hC hb ht hsum hdiff
  obtain ⟨v,hvB,hvt,hv,hav,hcv,hct⟩ :=
    two_cells_with_missing B C P a c t hac htB hC hc ht hsum hdiff
  obtain ⟨w,hwB,hwt,hw,haw,hdw,hdt⟩ :=
    two_cells_with_missing B C P a d t had htB hC hd ht hsum hdiff
  have huv := star_columns_distinct B C P b c t u v hbc hut hC hu hv hsum hdiff
  have huw := star_columns_distinct B C P b d t u w hbd hut hC hu hw hsum hdiff
  have hvw := star_columns_distinct B C P c d t v w hcd hvt hC hv hw hsum hdiff
  exact cross_star_impossible C P a b c d u v w t hab hac had hbc hbd hcd huv huw hvw
    hC.le hau hav haw hbt hct hdt hbu hcv hdw hsum hdiff

private theorem full_left_mid_impossible (X Y Z : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hx : X.card=3) (hy : Y.card=3) (hz : Z.card≤5) (hp : 9≤P.card)
    (hsub : P⊆X ×ˢ Y) (hAP : ∀ p∈P,2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ))) : False := by
  have he : P=X ×ˢ Y := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_product,hx,hy]; omega)
  obtain ⟨x₀,x₁,x₂,hx₀,hx₁,hX⟩ := sorted_three X hx
  obtain ⟨y₀,y₁,y₂,hy₀,hy₁,hY⟩ := sorted_three Y hy
  have hh : ∀ x∈({x₀,x₁,x₂}:Finset ℤ), ∀ y∈({y₀,y₁,y₂}:Finset ℤ), 2*y-x∈Z := by
    intro x hxx y hyy
    apply hAP (x,y)
    rw [he,hX,hY]
    exact Finset.mem_product.mpr ⟨hxx,hyy⟩
  have hEq := full_AP_three_three Z x₀ x₁ x₂ y₀ y₁ y₂ hx₀ hx₁ hy₀ hy₁ hz hh
  have h₀ : (x₀,y₀)∈P := by rw [he,hX,hY]; simp
  have h₁ : (x₁,y₂)∈P := by rw [he,hX,hY]; simp
  have hne := congrArg Prod.fst (hgap h₀ h₁ hEq)
  exact (ne_of_lt hx₀) hne

/-- Exact universal improvement of the previous 11-coordinate bound.
Both balanced patterns and the unbalanced 3x3 projection cases are excluded. -/
theorem ap_eleven_capacity_eight (X Y Z : Finset ℤ) (P : Finset (ℤ × ℤ))
    (htotal : X.card+Y.card+Z.card≤11)
    (hsub : P⊆X ×ˢ Y) (hAP : ∀ p∈P,2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card≤8 := by
  classical
  let f (p : ℤ × ℤ) := (p.1,2*p.2-p.1)
  let g (p : ℤ × ℤ) := (2*p.2-p.1,p.2)
  have hf : Function.Injective f := by
    intro p q he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    exact Prod.ext h1 (by omega)
  have hg : Function.Injective g := by
    intro p q he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [g] at h1 h2
    exact Prod.ext (by omega) h2
  let Q := P.image f
  let R := P.image g
  let C := Y.image (fun y => 2*y)
  have hQ : Q.card=P.card := Finset.card_image_of_injective _ hf
  have hR : R.card=P.card := Finset.card_image_of_injective _ hg
  have hC : C.card=Y.card := Finset.card_image_of_injective _ (by intro u v he; change 2*u=2*v at he; omega)
  have hQs : Q⊆X ×ˢ Z := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hq)).1,hAP q hq⟩
  have hRs : R⊆Z ×ˢ Y := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hAP q hq,(Finset.mem_product.mp (hsub hq)).2⟩
  have hXY : P.card≤X.card*Y.card := by simpa using Finset.card_le_card hsub
  have hXZ : P.card≤X.card*Z.card := by
    have hh := Finset.card_le_card hQs
    rwa [hQ,Finset.card_product] at hh
  have hZY : P.card≤Z.card*Y.card := by
    have hh := Finset.card_le_card hRs
    rwa [hR,Finset.card_product] at hh
  have hsum : ∀ q∈Q,q.1+q.2∈C := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨p.2,(Finset.mem_product.mp (hsub hp)).2,by dsimp [f]; omega⟩
  have hdiff : Set.InjOn (fun q : ℤ × ℤ => q.1-q.2) (Q : Set (ℤ × ℤ)) := by
    intro q hq u hu he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have h := hgap hp hv (by
      change p.2-p.1=v.2-v.1
      dsimp [f] at he
      omega)
    exact congrArg f h
  by_contra! hbad
  have hcases : (X.card=3 ∧ Y.card=3 ∧ Z.card≤5) ∨
      (X.card=3 ∧ Z.card=3 ∧ Y.card≤5) ∨
      (Y.card=3 ∧ Z.card=3 ∧ X.card≤5) ∨
      (X.card=3 ∧ Y.card=4 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=3 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=4 ∧ Z.card=3) := by
    have hx : X.card≤11 := by omega
    have hy : Y.card≤11 := by omega
    interval_cases X.card <;> interval_cases Y.card <;> omega
  rcases hcases with h|h|h|h|h|h
  · exact full_left_mid_impossible X Y Z P h.1 h.2.1 h.2.2 (by omega) hsub hAP hgap
  · have he : X ×ˢ Z=Q := (Finset.eq_of_subset_of_card_le hQs (by rw [Finset.card_product,h.1,h.2.1,hQ]; omega)).symm
    have hh := rectangle_capacity X Z C Q (by rw [he]) hsum hdiff
    omega
  · have hrAP : ∀ q∈R,2*q.2-q.1∈X := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      have hx := (Finset.mem_product.mp (hsub hp)).1
      have he : 2*(g p).2-(g p).1=p.1 := by dsimp [g]; omega
      rw [he]
      exact hx
    have hrgap : Set.InjOn (fun q : ℤ × ℤ => q.2-q.1) (R : Set (ℤ × ℤ)) := by
      intro q hq u hu he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact congrArg g (hgap hp hv (by
        change p.2-p.1=v.2-v.1
        dsimp [g] at he
        omega))
    exact full_left_mid_impossible Z Y X R h.2.1 h.1 h.2.2 (by omega) hRs hrAP hrgap
  · have hh := grid_three_four_four_eight X Z C Q h.1 h.2.2 (by omega) hQs hsum hdiff
    omega
  · have hh := grid_four_four_three_eight X Z C Q h.1 h.2.2 (by omega) hQs hsum hdiff
    omega
  · let T := Q.image Prod.swap
    have hT : T.card=Q.card := Finset.card_image_of_injective _ (by
      intro p q he
      have hh := congrArg Prod.swap he
      simpa using hh)
    have hTs : T⊆Z ×ˢ X := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      have hh := Finset.mem_product.mp (hQs hq)
      exact Finset.mem_product.mpr ⟨hh.2,hh.1⟩
    have htSum : ∀ p∈T,p.1+p.2∈C := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simpa [add_comm] using hsum q hq
    have htDiff : Set.InjOn (fun q : ℤ × ℤ => q.1-q.2) (T : Set (ℤ × ℤ)) := by
      intro p hp q hq he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      exact congrArg Prod.swap (hdiff hu hv (by
        change u.1-u.2=v.1-v.2
        change u.2-u.1=v.2-v.1 at he
        omega))
    have hh := grid_three_four_four_eight Z X C T h.2.2 h.1 (by omega) hTs htSum htDiff
    omega

theorem actual_good_le_eight (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S,0<a ∧ a≤N) (hg : (neighbors N x S).card≤11) :
    (S.filter (Good N x)).card≤8 := by
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  have hle : (interiorNeighbors N x S).card≤(neighbors N x S).card :=
    Finset.card_erase_le.trans Finset.card_erase_le
  rw [← hcard]
  exact ap_eleven_capacity_eight L M R P (by omega) hsub hAP hgap

/-- Both arithmetic cases now have the same pair wall 43. -/
theorem actual_twelve_uniform_pair_wall (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S,0<a ∧ a≤N) (hs : S.card=12)
    (hg : (neighbors N x S).card≤11) :
    43≤∑ a∈S,(slots N x a).card := by
  have hsum := sum_cost S N x hS
  have hr : (S.filter (Exceptional N x)).card≤1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    have h1 := (Finset.mem_filter.mp hb).2.1
    have h2 := (Finset.mem_filter.mp hc).2.1
    omega)
  have hh : (S.filter (fun b=>2*b=N)).card≤1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    have h1 := (Finset.mem_filter.mp hb).2
    have h2 := (Finset.mem_filter.mp hc).2
    omega)
  by_cases he : (S.filter (Exceptional N x)).card=0
  · have ht := actual_good_le_eight S N x hS hg
    omega
  · have ht := actual_aligned_good_le_six S N x hS hg (by omega)
    omega

#print axioms grid_three_four_four_eight
#print axioms grid_four_four_three_eight
#print axioms ap_eleven_capacity_eight
#print axioms actual_good_le_eight
#print axioms actual_twelve_uniform_pair_wall
end Erdos650OrderRigidity
