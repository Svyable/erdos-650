import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650
open Finset
open scoped BigOperators

/-- Two distinct translates of a nonempty set cannot both fit into a
set no larger than that set. -/
theorem ten_rectangle_impossible (A B C : Finset ℤ)
    (ha : 2 ≤ A.card) (hb : B.Nonempty) (hc : C.card ≤ B.card)
    (h : ∀ a ∈ A, ∀ b ∈ B, a+b ∈ C) : False := by
  have han : A.Nonempty := Finset.card_pos.mp (by omega)
  let lo := A.min' han
  let hi := A.max' han
  have hlo : lo ∈ A := Finset.min'_mem _ _
  have hhi : hi ∈ A := Finset.max'_mem _ _
  have hlt : lo < hi := by
    have hle : lo ≤ hi := Finset.min'_le _ _ hhi
    by_contra! hn
    have hs : A.card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha' b hb'
      have h1 := Finset.min'_le A a ha'
      have h2 := Finset.le_max' A a ha'
      have h3 := Finset.min'_le A b hb'
      have h4 := Finset.le_max' A b hb'
      change lo ≤ a at h1
      change a ≤ hi at h2
      change lo ≤ b at h3
      change b ≤ hi at h4
      omega)
    omega
  have him (a : ℤ) (ha' : a ∈ A) :
      B.image (fun b => a+b) = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hz
      exact h a ha' b hb'
    · rw [Finset.card_image_of_injective _ (by
          intro b b' hbb
          change a+b = a+b' at hbb
          omega)]
      exact hc
  let m := B.max' hb
  have hm : m ∈ B := Finset.max'_mem _ _
  have hC := h hi hhi m hm
  rw [← him lo hlo] at hC
  obtain ⟨b,hb',he⟩ := Finset.mem_image.mp hC
  have hbmax : b ≤ m := Finset.le_max' _ _ hb'
  change lo+b = hi+m at he
  omega

theorem ten_affine_rectangle_impossible (A B C : Finset ℤ)
    (a b c : ℤ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : 2 ≤ A.card) (hb : B.Nonempty) (hc : C.card ≤ B.card)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ C, a*x+b*y=c*z) : False := by
  apply ten_rectangle_impossible (A.image (a*·)) (B.image (b*·)) (C.image (c*·))
  · rwa [Finset.card_image_of_injective _ (by
      intro x y he
      exact Int.eq_of_mul_eq_mul_left ha0 he)]
  · obtain ⟨y,hy⟩ := hb
    exact ⟨b*y,Finset.mem_image_of_mem _ hy⟩
  · have hB : (B.image (b*·)).card = B.card := Finset.card_image_of_injective _ (by
      intro x y he
      exact Int.eq_of_mul_eq_mul_left hb0 he)
    rw [hB]
    exact Finset.card_image_le.trans hc
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,hz,he⟩ := h u hu v hv
    exact Finset.mem_image.mpr ⟨z,hz,he.symm⟩

/-- The arithmetic step behind the ten-point bound. It uses no equal
spacing assumption and no ordering of the three middle coordinates. -/
theorem ten_two_hits_repeat {a b y0 y1 y2 u v : ℤ}
    (_hab : a ≠ b) (huv : u ≠ v)
    (hu : u = y0 ∨ u = y1 ∨ u = y2)
    (hv : v = y0 ∨ v = y1 ∨ v = y2)
    (hU : 2*u-b = 2*y0-a ∨ 2*u-b = 2*y1-a ∨ 2*u-b = 2*y2-a)
    (hV : 2*v-b = 2*y0-a ∨ 2*v-b = 2*y1-a ∨ 2*v-b = 2*y2-a) :
    (u-b = y0-a ∨ u-b = y1-a ∨ u-b = y2-a) ∨
    (v-b = y0-a ∨ v-b = y1-a ∨ v-b = y2-a) := by
  rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl <;>
    rcases hU with hU | hU | hU <;>
    rcases hV with hV | hV | hV <;> omega

/-- Three rows of width three have at most seven entries when no two
distinct rows are full. -/
theorem ten_three_rows_seven (X Y : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hx : X.card=3) (hy : Y.card=3) (hsub : P ⊆ X ×ˢ Y)
    (hfull : ∀ a b : ℤ, a ≠ b →
      (∀ y ∈ Y, (a,y) ∈ P) → (∀ y ∈ Y, (b,y) ∈ P) → False) :
    P.card ≤ 7 := by
  classical
  let row (x : ℤ) := Y.filter fun y => (x,y) ∈ P
  have hrow (x : ℤ) : (row x).card ≤ 3 := by
    rw [← hy]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcov : P ⊆ X.biUnion (fun x => (row x).image (fun y => (x,y))) := by
    intro p hp
    have hxy := Finset.mem_product.mp (hsub hp)
    exact Finset.mem_biUnion.mpr ⟨p.1,hxy.1,Finset.mem_image.mpr
      ⟨p.2,Finset.mem_filter.mpr ⟨hxy.2,hp⟩,Prod.eta _⟩⟩
  have hsum : P.card ≤ ∑ x ∈ X, (row x).card := by
    apply (Finset.card_le_card hcov).trans
    apply (Finset.card_biUnion_le).trans
    apply Finset.sum_le_sum
    intro x _hx
    exact Finset.card_image_le
  have hall (a : ℤ) (ha : (row a).card=3) : ∀ y ∈ Y, (a,y) ∈ P := by
    have he : row a=Y := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset _ _) (by omega)
    intro y hy'
    have hh : y ∈ row a := he.symm ▸ hy'
    exact (Finset.mem_filter.mp hh).2
  obtain ⟨x0,x1,x2,h01,h02,h12,hX⟩ := Finset.card_eq_three.mp hx
  rw [hX] at hsum
  simp [Finset.sum_insert,h01,h02,h12] at hsum
  have h0 := hrow x0
  have h1 := hrow x1
  have h2 := hrow x2
  have hn01 : ¬ ((row x0).card=3 ∧ (row x1).card=3) := by
    rintro ⟨ha,hb⟩
    exact hfull x0 x1 h01 (hall x0 ha) (hall x1 hb)
  have hn02 : ¬ ((row x0).card=3 ∧ (row x2).card=3) := by
    rintro ⟨ha,hb⟩
    exact hfull x0 x2 h02 (hall x0 ha) (hall x2 hb)
  have hn12 : ¬ ((row x1).card=3 ∧ (row x2).card=3) := by
    rintro ⟨ha,hb⟩
    exact hfull x1 x2 h12 (hall x1 ha) (hall x2 hb)
  omega

/-- Two full AP rows with three middle coordinates consume at least
five right coordinates unless their selected steps repeat. -/
theorem ten_full_ap_rows_impossible (Y Z : Finset ℤ)
    (hy : Y.card=3) (hz : Z.card≤4) (a b : ℤ) (hab : a≠b)
    (ha : ∀ y ∈ Y, 2*y-a∈Z) (hb : ∀ y ∈ Y, 2*y-b∈Z)
    (hgap : ∀ u ∈ Y, ∀ v ∈ Y, u-b≠v-a) : False := by
  classical
  let U := Y.image (fun y=>2*y-a)
  let V := Y.image (fun y=>2*y-b)
  have hU : U.card=3 := by
    rw [Finset.card_image_of_injective _ (by intro u v h; dsimp at h; omega)]
    exact hy
  have hV : V.card=3 := by
    rw [Finset.card_image_of_injective _ (by intro u v h; dsimp at h; omega)]
    exact hy
  have hus : U ⊆ Z := by
    intro z hz'
    obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hz'
    exact ha y hy'
  have hvs : V ⊆ Z := by
    intro z hz'
    obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hz'
    exact hb y hy'
  have hc : (U∪V).card ≤ 4 :=
    (Finset.card_le_card (Finset.union_subset hus hvs)).trans hz
  have hi := Finset.card_union_add_card_inter U V
  have hi2 : 1 < (U∩V).card := by omega
  obtain ⟨z,hz',w,hw',hzw⟩ := Finset.one_lt_card.mp hi2
  obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz').2
  obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw').2
  have huv : u≠v := by
    intro he
    apply hzw
    change 2*u-b=z at heu
    change 2*v-b=w at hev
    omega
  obtain ⟨y0,y1,y2,_h01,_h02,_h12,hY⟩ := Finset.card_eq_three.mp hy
  have hymem (y : ℤ) (hh : y∈Y) : y=y0∨y=y1∨y=y2 := by
    simpa [hY] using hh
  have hy0 : y0∈Y := by simp [hY]
  have hy1 : y1∈Y := by simp [hY]
  have hy2 : y2∈Y := by simp [hY]
  have hou : 2*u-b=2*y0-a∨2*u-b=2*y1-a∨2*u-b=2*y2-a := by
    obtain ⟨y,hh,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz').1
    change 2*y-a=z at he
    change 2*u-b=z at heu
    rcases hymem y hh with rfl|rfl|rfl <;> omega
  have hov : 2*v-b=2*y0-a∨2*v-b=2*y1-a∨2*v-b=2*y2-a := by
    obtain ⟨y,hh,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw').1
    change 2*y-a=w at he
    change 2*v-b=w at hev
    rcases hymem y hh with rfl|rfl|rfl <;> omega
  have hr := ten_two_hits_repeat hab huv (hymem u hu) (hymem v hv) hou hov
  rcases hr with (h|h|h)|(h|h|h)
  · exact hgap u hu y0 hy0 h
  · exact hgap u hu y1 hy1 h
  · exact hgap u hu y2 hy2 h
  · exact hgap v hv y0 hy0 h
  · exact hgap v hv y1 hy1 h
  · exact hgap v hv y2 hy2 h

theorem ten_ap_three_three_four (X Y Z : Finset ℤ)
    (hx : X.card=3) (hy : Y.card=3) (hz : Z.card≤4)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p∈P, 2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ=>p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card≤7 := by
  apply ten_three_rows_seven X Y P hx hy hsub
  intro a b hab ha hb
  apply ten_full_ap_rows_impossible Y Z hy hz a b hab
  · intro y hy'
    exact hAP (a,y) (ha y hy')
  · intro y hy'
    exact hAP (b,y) (hb y hy')
  · intro u hu v hv he
    have hh := hgap (hb u hu) (ha v hv) he
    exact hab (congrArg Prod.fst hh).symm

/-- A common sum across two full rows repeats the crossed difference. -/
theorem ten_sumdiff_three_three_four (A B C : Finset ℤ)
    (ha : A.card=3) (hb : B.card=3) (hc : C.card≤4)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ A ×ˢ B)
    (hsum : ∀ p∈P, p.1+p.2∈C)
    (hdiff : Set.InjOn (fun p : ℤ × ℤ=>p.1-p.2) (P : Set (ℤ × ℤ))) :
    P.card≤7 := by
  classical
  apply ten_three_rows_seven A B P ha hb hsub
  intro a b hab hfa hfb
  let U := B.image (fun y=>a+y)
  let V := B.image (fun y=>b+y)
  have hU : U.card=3 := by
    rw [Finset.card_image_of_injective _ (by intro u v h; dsimp at h; omega)]
    exact hb
  have hV : V.card=3 := by
    rw [Finset.card_image_of_injective _ (by intro u v h; dsimp at h; omega)]
    exact hb
  have hus : U ⊆ C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hsum (a,y) (hfa y hy)
  have hvs : V ⊆ C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hsum (b,y) (hfb y hy)
  have huc : (U∪V).card≤4 :=
    (Finset.card_le_card (Finset.union_subset hus hvs)).trans hc
  have hi := Finset.card_union_add_card_inter U V
  have hin : (U∩V).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := hin
  obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
  obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
  have hcross : (a,v).1-(a,v).2=(b,u).1-(b,u).2 := by
    change a+u=z at heu
    change b+v=z at hev
    dsimp
    omega
  have he := hdiff (hfa v hv) (hfb u hu) hcross
  exact hab (congrArg Prod.fst he)

theorem ten_ap_three_four_three (X Y Z : Finset ℤ)
    (hx : X.card=3) (hy : Y.card≤4) (hz : Z.card=3)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p∈P, 2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ=>p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card≤7 := by
  classical
  let f (p : ℤ × ℤ) : ℤ × ℤ := (p.1,2*p.2-p.1)
  let Q := P.image f
  have hf : Function.Injective f := by
    intro p q he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    exact Prod.ext h1 (by omega)
  have hQsub : Q ⊆ X ×ˢ Z := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,hAP p hp⟩
  have hQsum : ∀ q∈Q,q.1+q.2∈Y.image (fun y=>2*y) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨p.2,(Finset.mem_product.mp (hsub hp)).2,?_⟩
    dsimp [f]
    omega
  have hQdiff : Set.InjOn (fun q : ℤ × ℤ=>q.1-q.2) (Q : Set (ℤ × ℤ)) := by
    intro q hq r hr he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    have hpq : p=u := hgap hp hu (by
      change p.2-p.1=u.2-u.1
      dsimp [f] at he
      omega)
    exact congrArg f hpq
  have ht := ten_sumdiff_three_three_four X Z (Y.image (fun y=>2*y))
    hx hz (Finset.card_image_le.trans hy) Q hQsub hQsum hQdiff
  rwa [Finset.card_image_of_injective _ hf] at ht

/-- Ten coordinate points contain at most seven selected APs whose
common differences are distinct. The sets are arbitrary integer sets. -/
theorem distinct_gap_ten_points (X Y Z : Finset ℤ)
    (htotal : X.card+Y.card+Z.card≤10)
    (P : Finset (ℤ × ℤ)) (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p∈P,2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ=>p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card≤7 := by
  classical
  let f (p : ℤ × ℤ) : ℤ × ℤ := (p.1,2*p.2-p.1)
  let g (p : ℤ × ℤ) : ℤ × ℤ := (p.2,2*p.2-p.1)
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
    exact Prod.ext (by omega) h1
  have hfs : P.image f ⊆ X ×ˢ Z := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,hAP p hp⟩
  have hgs : P.image g ⊆ Y ×ˢ Z := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).2,hAP p hp⟩
  have hXY : P.card≤X.card*Y.card := by
    simpa using Finset.card_le_card hsub
  have hXZ : P.card≤X.card*Z.card := by
    have h := Finset.card_le_card hfs
    rwa [Finset.card_image_of_injective _ hf,Finset.card_product] at h
  have hYZ : P.card≤Y.card*Z.card := by
    have h := Finset.card_le_card hgs
    rwa [Finset.card_image_of_injective _ hg,Finset.card_product] at h
  by_contra! hbad
  have hX : X.card≤10 := by omega
  have hY : Y.card≤10 := by omega
  have hcases :
      (X.card=2 ∧ Y.card=4 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=2 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=4 ∧ Z.card=2) ∨
      (X.card=3 ∧ Y.card=3 ∧ Z.card≤4) ∨
      (X.card=3 ∧ Y.card=4 ∧ Z.card=3) ∨
      (X.card=4 ∧ Y.card=3 ∧ Z.card=3) := by
    interval_cases X.card <;> interval_cases Y.card <;> omega
  rcases hcases with h | h | h | h | h | h
  · have heq : P=X ×ˢ Y := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_product,h.1,h.2.1]
      omega)
    apply ten_affine_rectangle_impossible X Y Z (-1) 2 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro x hx y hy
    have hp : (x,y)∈P := by rw [heq]; exact Finset.mem_product.mpr ⟨hx,hy⟩
    refine ⟨2*y-x,hAP (x,y) hp,?_⟩
    omega
  · have heq : P=X ×ˢ Y := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_product,h.1,h.2.1]
      omega)
    apply ten_affine_rectangle_impossible Y X Z 2 (-1) 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro y hy x hx
    have hp : (x,y)∈P := by rw [heq]; exact Finset.mem_product.mpr ⟨hx,hy⟩
    refine ⟨2*y-x,hAP (x,y) hp,?_⟩
    omega
  · have heq : P.image f=X ×ˢ Z := Finset.eq_of_subset_of_card_le hfs (by
      rw [Finset.card_product,Finset.card_image_of_injective _ hf,h.1,h.2.2]
      omega)
    apply ten_affine_rectangle_impossible Z X Y 1 1 2 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro z hz x hx
    have hp : (x,z)∈P.image f := by rw [heq]; exact Finset.mem_product.mpr ⟨hx,hz⟩
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hp
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    refine ⟨p.2,(Finset.mem_product.mp (hsub hp)).2,?_⟩
    omega
  · exact (not_le_of_gt hbad)
      (ten_ap_three_three_four X Y Z h.1 h.2.1 h.2.2 P hsub hAP hgap)
  · exact (not_le_of_gt hbad)
      (ten_ap_three_four_three X Y Z h.1 (by omega) h.2.2 P hsub hAP hgap)
  · let k (p : ℤ × ℤ) : ℤ × ℤ := (2*p.2-p.1,p.2)
    let Q := P.image k
    have hk : Function.Injective k := by
      intro p q he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp [k] at h1 h2
      exact Prod.ext (by omega) h2
    have hQs : Q ⊆ Z ×ˢ Y := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨hAP p hp,(Finset.mem_product.mp (hsub hp)).2⟩
    have hQa : ∀ q∈Q,2*q.2-q.1∈X := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      have hh := (Finset.mem_product.mp (hsub hp)).1
      change 2*p.2-(2*p.2-p.1)∈X
      convert hh using 1
      omega
    have hQg : Set.InjOn (fun q : ℤ × ℤ=>q.2-q.1) (Q : Set (ℤ × ℤ)) := by
      intro q hq r hr he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
      have hpq : p=u := hgap hp hu (by
        change p.2-p.1=u.2-u.1
        dsimp [k] at he
        omega)
      exact congrArg k hpq
    have ht := ten_ap_three_three_four Z Y X h.2.2 h.2.1 (by omega) Q hQs hQa hQg
    have hcard : Q.card=P.card := Finset.card_image_of_injective _ hk
    omega

/-- Sharpness: the constant seven cannot be lowered to six. -/
theorem ten_point_seven_control :
    let X : Finset ℤ := {0,2,4,6}
    let Y : Finset ℤ := {10,11}
    let Z : Finset ℤ := {14,16,18,20}
    let P : Finset (ℤ × ℤ) :=
      {(0,10),(2,10),(4,10),(6,10),(2,11),(4,11),(6,11)}
    X.card+Y.card+Z.card=10 ∧ P.card=7 ∧
      P ⊆ X ×ˢ Y ∧ (∀ p∈P,2*p.2-p.1∈Z) ∧
      (∀ p∈P,∀ q∈P,p.2-p.1=q.2-q.1 → p=q) := by
  decide

/-- If distinctness of the common differences is dropped, eight APs
already fit into ten coordinate points. -/
theorem ten_point_gap_falsifier :
    let X : Finset ℤ := {0,2,4}
    let Y : Finset ℤ := {0,1,2,3}
    let Z : Finset ℤ := {0,2,4}
    let P : Finset (ℤ × ℤ) :=
      {(0,0),(0,1),(0,2),(2,1),(2,2),(2,3),(4,2),(4,3)}
    X.card+Y.card+Z.card=10 ∧ P.card=8 ∧
      P ⊆ X ×ˢ Y ∧ (∀ p∈P,2*p.2-p.1∈Z) ∧
      (0,0)∈P ∧ (2,2)∈P ∧
      ((0,0) : ℤ × ℤ)≠(2,2) ∧ (0 : ℤ)-0=2-2 := by
  decide

#print axioms ten_point_gap_falsifier
#print axioms ten_point_seven_control
#print axioms ten_two_hits_repeat
#print axioms ten_full_ap_rows_impossible
#print axioms ten_sumdiff_three_three_four
#print axioms distinct_gap_ten_points
end Erdos650
