import RankGridAdapter
import CrossedRow
import F3TenEndpoint
import ActualBridge

set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650RankAdapter
open Finset
open scoped BigOperators

theorem ap_eleven_capacity_eight (X Y Z : Finset ℤ) (P : Finset (ℤ × ℤ))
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
  by_cases hxy : X.card=3 ∧ Y.card=3
  · exact False.elim (full_three_three_AP X Y Z P hxy.1 hxy.2 (by omega) hsub (by omega) hAP hgap)
  by_cases hyz : Y.card=3 ∧ Z.card=3
  · let T := P.image (fun p : ℤ×ℤ => (2*p.2-p.1,p.2))
    have hT : T.card=P.card := Finset.card_image_of_injective _ (by
      intro p q he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change 2*p.2-p.1=2*q.2-q.1 at h1
      change p.2=q.2 at h2
      exact Prod.ext (by omega) h2)
    have hTs : T⊆Z×ˢY := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hAP q hq,(Finset.mem_product.mp (hsub hq)).2⟩
    have hTA : ∀ p∈T,2*p.2-p.1∈X := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      change 2*q.2-(2*q.2-q.1)∈X
      rw [show 2*q.2-(2*q.2-q.1)=q.1 by omega]
      exact (Finset.mem_product.mp (hsub hq)).1
    have hTd : Set.InjOn (fun p : ℤ×ℤ => p.2-p.1) (T:Set (ℤ×ℤ)) := by
      intro p hp q hq heq
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
      change a.2-(2*a.2-a.1)=b.2-(2*b.2-b.1) at heq
      have hab := hgap ha hb (by change a.2-a.1=b.2-b.1; omega)
      rw [hab]
    exact False.elim (full_three_three_AP Z Y X T hyz.2 hyz.1 (by omega) hTs (by omega) hTA hTd)
  by_cases hxz : X.card=3 ∧ Z.card=3
  · have he : Q=X×ˢZ := Finset.eq_of_subset_of_card_le hfs (by rw [Finset.card_product,hxz.1,hxz.2]; omega)
    have hh := Erdos650CrossedRow.rectangle_capacity X Z C Q (by rw [he]) hs hd
    rw [hxz.1,hxz.2,hC] at hh
    omega
  have hcases : (X.card=3 ∧ Y.card=4 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=3 ∧ Z.card=4) ∨
      (X.card=4 ∧ Y.card=4 ∧ Z.card=3) := by
    interval_cases X.card <;> interval_cases Y.card <;> omega
  rcases hcases with h|h|h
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


open Erdos650TenEndpoint

theorem actual_good_le_eight (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N)
    (hg : (neighbors N x S).card≤11) :
    (S.filter (Good N x)).card≤8 := by
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  have hle : (interiorNeighbors N x S).card≤(neighbors N x S).card :=
    (Finset.card_erase_le).trans Finset.card_erase_le
  rw [←hcard]
  exact ap_eleven_capacity_eight L M R P (by omega) hsub hAP hgap

theorem actual_twelve_pair_wall_strong (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hs : S.card=12)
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
  · have ht := Erdos650CrossedRow.actual_aligned_good_le_six S N x hS hg (by omega)
    omega

#print axioms ap_eleven_capacity_eight
#print axioms actual_good_le_eight
#print axioms actual_twelve_pair_wall_strong
end Erdos650RankAdapter
