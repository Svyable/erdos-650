import Star
import Path

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650Saturation
open Finset
open Erdos650CrossedRow

theorem ordered_three (X : Finset ℤ) (hc : X.card=3) :
    ∃ a b c : ℤ, a<b ∧ b<c ∧ X={a,b,c} := by
  classical
  let e := X.orderEmbOfFin hc
  have hm (i : Fin 3) : e i∈X := X.orderEmbOfFin_mem hc i
  have h01 : e 0<e 1 := e.strictMono (by decide)
  have h12 : e 1<e 2 := e.strictMono (by decide)
  refine ⟨e 0,e 1,e 2,h01,h12,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> apply hm
  · have hne01 : e 0≠e 1 := ne_of_lt h01
    have hne02 : e 0≠e 2 := ne_of_lt (h01.trans h12)
    have hne12 : e 1≠e 2 := ne_of_lt h12
    simp [hc,hne01,hne02,hne12]

theorem full_ap_33 (X Y Z : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hx : X.card=3) (hy : Y.card=3) (hz : Z.card≤5)
    (hsub : P⊆X ×ˢ Y)
    (hAP : ∀ p∈P, 2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card≤8 := by
  by_contra! hn
  have hfull : P=X ×ˢ Y := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_product,hx,hy]; omega)
  obtain ⟨a,b,c,hab,hbc,hX⟩ := ordered_three X hx
  obtain ⟨u,v,w,huv,hvw,hY⟩ := ordered_three Y hy
  have hmem (x y : ℤ) (h1 : x∈({a,b,c}:Finset ℤ)) (h2 : y∈({u,v,w}:Finset ℤ)) :
      (x,y)∈P := by
    rw [hfull,hX,hY]
    exact Finset.mem_product.mpr ⟨h1,h2⟩
  have h := full_three_ap_path Z a b c u v w hab hbc huv hvw hz
    (fun x hx y hy => hAP _ (hmem x y hx hy))
  rcases h with h|h
  · have he : (c,w)=(b,u) := hgap (hmem c w (by simp) (by simp)) (hmem b u (by simp) (by simp)) h
    have hh := congrArg Prod.fst he
    change c=b at hh
    omega
  · have he : (b,w)=(a,u) := hgap (hmem b w (by simp) (by simp)) (hmem a u (by simp) (by simp)) h
    have hh := congrArg Prod.fst he
    change b=a at hh
    omega

#print axioms ordered_three
#print axioms full_ap_33
theorem ap_eleven_sharp (X Y Z : Finset ℤ) (P : Finset (ℤ × ℤ))
    (htotal : X.card+Y.card+Z.card≤11)
    (hsub : P ⊆ X ×ˢ Y)
    (hAP : ∀ p∈P, 2*p.2-p.1∈Z)
    (hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (P : Set (ℤ × ℤ))) :
    P.card≤8 := by
  classical
  let f (p : ℤ × ℤ) := (p.1,2*p.2-p.1)
  let g (p : ℤ × ℤ) := (p.2,2*p.2-p.1)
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
    have hh := Finset.card_le_card hfs
    rwa [Finset.card_image_of_injective _ hf,Finset.card_product] at hh
  have hYZ : P.card≤Y.card*Z.card := by
    have hh := Finset.card_le_card hgs
    rwa [Finset.card_image_of_injective _ hg,Finset.card_product] at hh
  let Q := P.image f
  let C := Y.image (fun y => 2*y)
  have hC : C.card=Y.card :=
    Finset.card_image_of_injective _ (by intro u v h; change 2*u=2*v at h; omega)
  have hQ : Q.card=P.card := Finset.card_image_of_injective _ hf
  have hs : ∀ q∈Q, q.1+q.2∈C := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨p.2,(Finset.mem_product.mp (hsub hp)).2,by dsimp [f]; omega⟩
  have hd : Set.InjOn (fun q : ℤ × ℤ => q.1-q.2) (Q : Set (ℤ × ℤ)) := by
    intro q hq r hr he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    have hpq : p=u := hgap hp hu (by
      change p.2-p.1=u.2-u.1
      dsimp [f] at he
      omega)
    exact congrArg f hpq
  by_contra! hbad
  have hx : X.card≤11 := by omega
  have hy : Y.card≤11 := by omega
  have hcases : (X.card=3 ∧ Y.card=3) ∨
      (Y.card=3 ∧ Z.card=3) ∨
      (X.card=3 ∧ Z.card=3) ∨
      (X.card=3 ∧ Y.card=4 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=3 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=4 ∧ Z.card=3) := by
    interval_cases X.card <;> interval_cases Y.card <;> omega
  rcases hcases with h|h|h|h|h|h
  · have hh := full_ap_33 X Y Z P h.1 h.2 (by omega) hsub hAP hgap
    omega
  · let R := P.image (fun p : ℤ × ℤ => (2*p.2-p.1,p.2))
    have hinj : Function.Injective (fun p : ℤ × ℤ => (2*p.2-p.1,p.2)) := by
      intro p q he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change 2*p.2-p.1=2*q.2-q.1 at h1
      change p.2=q.2 at h2
      exact Prod.ext (by omega) h2
    have hR : R.card=P.card := Finset.card_image_of_injective _ hinj
    have hRs : R⊆Z ×ˢ Y := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_product.mpr ⟨hAP p hp,(Finset.mem_product.mp (hsub hp)).2⟩
    have hRA : ∀ p∈R, 2*p.2-p.1∈X := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      have he : 2*p.2-(2*p.2-p.1)=p.1 := by omega
      change 2*p.2-(2*p.2-p.1)∈X
      rw [he]
      exact (Finset.mem_product.mp (hsub hp)).1
    have hRd : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (R : Set (ℤ × ℤ)) := by
      intro p hp q hq he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      have heq : u=v := hgap hu hv (by
        change u.2-(2*u.2-u.1)=v.2-(2*v.2-v.1) at he
        change u.2-u.1=v.2-v.1
        omega)
      rw [heq]
    have hh := full_ap_33 Z Y X R h.2 h.1 (by omega) hRs hRA hRd
    omega
  · have hfull : X ×ˢ Z=Q := by
      symm
      have hfs' : Q ⊆ X ×ˢ Z := hfs
      apply Finset.eq_of_subset_of_card_le hfs'
      rw [Finset.card_product,h.1,h.2]
      omega
    have hh := rectangle_capacity X Z C Q (by rw [hfull]) hs hd
    rw [h.1,h.2] at hh
    omega
  · have hh := grid_three_four_four_sharp X Z C Q h.1 h.2.2 (by omega) hfs hs hd
    omega
  · have hh := grid_four_four_three_sharp X Z C Q h.1 h.2.2 (by omega) hfs hs hd
    omega
  · let R := Q.image Prod.swap
    have hR : R.card=Q.card := Finset.card_image_of_injective _ (by
      intro p q he
      have hh := congrArg Prod.swap he
      simpa using hh)
    have hRs : R ⊆ Z ×ˢ X := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      have hh := Finset.mem_product.mp (hfs hq)
      exact Finset.mem_product.mpr ⟨hh.2,hh.1⟩
    have hsum : ∀ r∈R, r.1+r.2∈C := by
      intro r hr
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
      simpa [add_comm] using hs q hq
    have hdiff : Set.InjOn (fun q : ℤ × ℤ => q.1-q.2) (R : Set (ℤ × ℤ)) := by
      intro q hq r hr he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
      have hpq : p=u := hd hp hu (by
        change p.1-p.2=u.1-u.2
        change p.2-p.1=u.2-u.1 at he
        omega)
      exact congrArg Prod.swap hpq
    have hh := grid_three_four_four_sharp Z X C R h.2.2 h.1 (by omega) hRs hsum hdiff
    omega


/-- Sharp control using eight disjoint ordered APs. -/
theorem sharp_eight_control :
    let X : Finset ℤ := {0,2,4}
    let Y : Finset ℤ := {51,52,55,56}
    let Z : Finset ℤ := {100,102,108,110}
    let P : Finset (ℤ × ℤ) :=
      {(0,51),(0,55),(2,51),(2,52),(2,55),(2,56),(4,52),(4,56)}
    X.card+Y.card+Z.card=11 ∧ P.card=8 ∧ P⊆X ×ˢ Y ∧
    (∀ p∈P, 2*p.2-p.1∈Z) ∧
    (∀ p∈P, ∀ q∈P, p.2-p.1=q.2-q.1 → p=q) := by decide

/-- At most 42 selected pairs would now suffice at both endpoints. -/
theorem unified_twelve_gate (P t r h : ℕ)
    (hp : P≤42) (hr : r≤1) (hh : h≤1)
    (ht0 : r=0 → t≤8) (ht1 : r=1 → t≤6) :
    P+2*t+4*r+h≤59 := by
  by_cases he : r=0
  · have ht := ht0 he
    omega
  · have ht := ht1 (by omega)
    omega

#print axioms unified_twelve_gate
#print axioms ap_eleven_sharp
#print axioms sharp_eight_control
end Erdos650Saturation
