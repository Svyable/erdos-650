import Mathlib
import F3TenEndpoint
import DistinctGapTen
import ElevenCapacity

/-!
Exact eleven-divisor assembly for Erdős 650 in an open 3N interval.

The rectangle and eight-coordinate core below is adapted from
Svyable/erdos-650 PR #11, exact source commit
9cfa42fd19125487b2ec80f67d4b159d7dd5f68f. It is kept here under a
separate namespace because the canonical F3Nine module on main uses
the independent triangle-packing proof. The only alteration to that
finite core is allowing total coordinate cardinality at most eight.

The public conclusion uses Erdos650Three.f3, the canonical definition
already imported by F3Ten. All arithmetic and analytic hypotheses
are discharged; no prime estimate or asymptotic input is used.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos650ElevenPairs
open Finset
open scoped BigOperators
open Erdos650TenEndpoint

theorem rectangle_impossible (A B C : Finset ℤ)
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
    have he : lo = hi := le_antisymm hle hn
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

theorem affine_rectangle_impossible (A B C : Finset ℤ)
    (a b c : ℤ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : 2 ≤ A.card) (hb : B.Nonempty) (hc : C.card ≤ B.card)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ C, a*x+b*y=c*z) : False := by
  apply rectangle_impossible (A.image (a*·)) (B.image (b*·)) (C.image (c*·))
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

/-- Any two coordinates of an arithmetic progression determine the third.
Three finite coordinate sets of total size 8 cannot contain 6 distinct
arithmetic progressions crossing all three. -/
theorem eight_points_five_triples (L M R : Finset ℤ)
    (T : Finset (ℤ × ℤ × ℤ))
    (hsize : L.card + M.card + R.card ≤ 8)
    (hT : ∀ t ∈ T, t.1 ∈ L ∧ t.2.1 ∈ M ∧ t.2.2 ∈ R ∧
      t.1 + t.2.2 = 2*t.2.1) : T.card ≤ 5 := by
  by_contra! h
  let f (t : ℤ × ℤ × ℤ) := (t.1,t.2.1)
  let g (t : ℤ × ℤ × ℤ) := (t.2.1,t.2.2)
  let k (t : ℤ × ℤ × ℤ) := (t.1,t.2.2)
  have hf : Set.InjOn f ↑T := by
    intro t ht u hu he
    have ht' := (hT t ht).2.2.2
    have hu' := (hT u hu).2.2.2
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change t.1 = u.1 at h1
    change t.2.1 = u.2.1 at h2
    have h3 : t.2.2 = u.2.2 := by omega
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hg : Set.InjOn g ↑T := by
    intro t ht u hu he
    have ht' := (hT t ht).2.2.2
    have hu' := (hT u hu).2.2.2
    have h2 := congrArg Prod.fst he
    have h3 := congrArg Prod.snd he
    change t.2.1 = u.2.1 at h2
    change t.2.2 = u.2.2 at h3
    have h1 : t.1 = u.1 := by omega
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hk : Set.InjOn k ↑T := by
    intro t ht u hu he
    have ht' := (hT t ht).2.2.2
    have hu' := (hT u hu).2.2.2
    have h1 := congrArg Prod.fst he
    have h3 := congrArg Prod.snd he
    change t.1 = u.1 at h1
    change t.2.2 = u.2.2 at h3
    have h2 : t.2.1 = u.2.1 := by omega
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hfs : T.image f ⊆ L ×ˢ M := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨(hT t ht).1,(hT t ht).2.1⟩
  have hgs : T.image g ⊆ M ×ˢ R := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨(hT t ht).2.1,(hT t ht).2.2.1⟩
  have hks : T.image k ⊆ L ×ˢ R := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨(hT t ht).1,(hT t ht).2.2.1⟩
  have hfc := Finset.card_le_card hfs
  have hgc := Finset.card_le_card hgs
  have hkc := Finset.card_le_card hks
  rw [Finset.card_image_of_injOn hf,Finset.card_product] at hfc
  rw [Finset.card_image_of_injOn hg,Finset.card_product] at hgc
  rw [Finset.card_image_of_injOn hk,Finset.card_product] at hkc
  have hL : L.card ≤ 8 := by omega
  have hM : M.card ≤ 8 := by omega
  have hcases :
      (L.card=2 ∧ M.card=3 ∧ R.card=3) ∨
      (L.card=3 ∧ M.card=2 ∧ R.card=3) ∨
      (L.card=3 ∧ M.card=3 ∧ R.card=2) := by
    interval_cases L.card <;> interval_cases M.card <;> omega
  rcases hcases with hcase | hcase | hcase
  · have heq : T.image f = L ×ˢ M := Finset.eq_of_subset_of_card_le hfs (by
      rw [Finset.card_product,Finset.card_image_of_injOn hf,hcase.1,hcase.2.1]
      omega)
    apply affine_rectangle_impossible L M R (-1) 2 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro x hx y hy
    have hm : (x,y) ∈ L ×ˢ M := Finset.mem_product.mpr ⟨hx,hy⟩
    rw [← heq] at hm
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change t.1 = x at h1
    change t.2.1 = y at h2
    refine ⟨t.2.2,(hT t ht).2.2.1,?_⟩
    have hh := (hT t ht).2.2.2
    omega
  · have heq : T.image f = L ×ˢ M := Finset.eq_of_subset_of_card_le hfs (by
      rw [Finset.card_product,Finset.card_image_of_injOn hf,hcase.1,hcase.2.1]
      omega)
    apply affine_rectangle_impossible M L R 2 (-1) 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro y hy x hx
    have hm : (x,y) ∈ L ×ˢ M := Finset.mem_product.mpr ⟨hx,hy⟩
    rw [← heq] at hm
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change t.1 = x at h1
    change t.2.1 = y at h2
    refine ⟨t.2.2,(hT t ht).2.2.1,?_⟩
    have hh := (hT t ht).2.2.2
    omega
  · have heq : T.image g = M ×ˢ R := Finset.eq_of_subset_of_card_le hgs (by
      rw [Finset.card_product,Finset.card_image_of_injOn hg,hcase.2.1,hcase.2.2]
      omega)
    apply affine_rectangle_impossible R M L (-1) 2 1 (by decide) (by decide)
      (by omega) (Finset.card_pos.mp (by omega)) (by omega)
    intro z hz y hy
    have hm : (y,z) ∈ M ×ˢ R := Finset.mem_product.mpr ⟨hy,hz⟩
    rw [← heq] at hm
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
    have h2 := congrArg Prod.fst he
    have h3 := congrArg Prod.snd he
    change t.2.1 = y at h2
    change t.2.2 = z at h3
    refine ⟨t.1,(hT t ht).1,?_⟩
    have hh := (hT t ht).2.2.2
    omega


/-- Pair-coordinate adapter for the eight-point capacity. -/
theorem eight_points_five_pairs (L M R : Finset ℤ)
    (P : Finset (ℤ × ℤ)) (hsize : L.card+M.card+R.card≤8)
    (hsub : P ⊆ L ×ˢ M) (hAP : ∀ p∈P, 2*p.2-p.1∈R) :
    P.card≤5 := by
  classical
  let f (p : ℤ × ℤ) : ℤ × ℤ × ℤ := (p.1,p.2,2*p.2-p.1)
  let T := P.image f
  have hf : Function.Injective f := by
    intro p q h
    have h1 : p.1=q.1 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
    have h2 : p.2=q.2 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
    exact Prod.ext h1 h2
  have hcard : T.card=P.card := Finset.card_image_of_injective _ hf
  have hT : ∀ t∈T, t.1∈L ∧ t.2.1∈M ∧ t.2.2∈R ∧
      t.1+t.2.2=2*t.2.1 := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    have hcoords := Finset.mem_product.mp (hsub hp)
    refine ⟨hcoords.1,hcoords.2,hAP p hp,?_⟩
    dsimp [f]
    ring
  have h := eight_points_five_triples L M R T hsize hT
  rwa [hcard] at h

theorem good_count_le_seven (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hg : (neighbors N x S).card≤10) :
    (S.filter (Good N x)).card≤7 := by
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  have hle : (interiorNeighbors N x S).card≤(neighbors N x S).card :=
    (Finset.card_erase_le).trans Finset.card_erase_le
  rw [← hcard]
  exact Erdos650.distinct_gap_ten_points L M R (by omega) P hsub hAP hgap

/-- The exceptional endpoint removes both internal boundary anchors,
leaving at most eight coordinates for the exact-three blocks. -/
theorem exceptional_good_count_le_five (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hg : (neighbors N x S).card≤10)
    (he : 0<(S.filter (Exceptional N x)).card) :
    (S.filter (Good N x)).card≤5 := by
  obtain ⟨hy,hz,hN⟩ := exceptional_anchors S N x hS he
  have hz' : x+2*N∈(neighbors N x S).erase (x+N) :=
    Finset.mem_erase.mpr ⟨by omega,hz⟩
  have hsize : (interiorNeighbors N x S).card≤8 := by
    unfold interiorNeighbors
    rw [Finset.card_erase_of_mem hz',Finset.card_erase_of_mem hy]
    omega
  obtain ⟨L,M,R,P,hs,hcard,hsub,hAP,hgap⟩ := good_model S N x hS
  rw [← hcard]
  exact eight_points_five_pairs L M R P (by omega) hsub hAP

/-- Hall's neighborhood inequality for every set of at most eleven
divisors. The new case is the exact hypothetical size pair (11,10). -/
theorem neighborhood_ge (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a∈S, 0<a ∧ a≤N) (hs : S.card≤11) :
    S.card≤(neighbors N x S).card := by
  classical
  by_cases hs10 : S.card≤10
  · exact Erdos650TenEndpoint.neighborhood_ge S N x hS hs10
  have hs11 : S.card=11 := by omega
  by_contra! hbad
  have hg_le : (neighbors N x S).card≤10 := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  have hTcard : (S.erase a).card=10 := by
    rw [Finset.card_erase_of_mem ha,hs11]
  have hTvalid : ∀ b∈S.erase a, 0<b ∧ b≤N :=
    fun b hb => hS b (Finset.mem_of_mem_erase hb)
  have hTen := Erdos650TenEndpoint.neighborhood_ge (S.erase a) N x hTvalid (by omega)
  have hsub : neighbors N x (S.erase a) ⊆ neighbors N x S := by
    intro b hb
    obtain ⟨hb,c,hc,hd⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hb,c,Finset.mem_of_mem_erase hc,hd⟩
  have hcard := Finset.card_le_card hsub
  have hg10 : (neighbors N x S).card=10 := by omega
  have hcap := selected_pair_capacity_le39 S N x hS hg10
  have hsum := sum_cost S N x hS
  have hn : (S.filter (Exceptional N x)).card≤1 := Finset.card_le_one.mpr (by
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
  · have ht := good_count_le_seven S N x hS hg_le
    omega
  · have ht := exceptional_good_count_le_five S N x hS hg_le (by omega)
    omega

theorem matching_of_card_le_eleven (m N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=m) (hm : m≤11)
    (x : ℝ) (hx : 1≤x) :
    ∃ a b : Fin m → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i ∣ b i) := by
  classical
  let e : ↥A ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hcard])
  let a : Fin m → ℕ := fun i => (e.symm i).val
  have ha : Function.Injective a := fun i j h =>
    e.symm.injective (Subtype.ext h)
  have ham : ∀ i, a i∈A := fun i => (e.symm i).property
  let z : ℤ := ⌊x⌋
  let t (i : Fin m) : Finset ℤ :=
    (Finset.Ioo z (z+3*(N:ℤ))).filter (fun b => (a i:ℤ) ∣ b)
  have hhall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    let S := s.image (fun i => (a i:ℤ))
    have hc : S.card=s.card := Finset.card_image_of_injective _ (by
      intro i j hij
      exact ha (Int.ofNat.inj hij))
    have hS : ∀ v∈S, 0<v ∧ v≤(N:ℤ) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      have hh := Finset.mem_Icc.mp (hA (ham i))
      exact ⟨by exact_mod_cast (show 0<a i by omega),by exact_mod_cast hh.2⟩
    have hcardS : S.card≤11 := by
      rw [hc]
      have hh := Finset.card_le_univ s
      simp only [Fintype.card_fin] at hh
      omega
    have heq : neighbors (N:ℤ) z S = s.biUnion t := by
      ext b
      simp only [neighbors,Finset.mem_filter,Finset.mem_biUnion]
      constructor
      · rintro ⟨hb,v,hv,hd⟩
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        exact ⟨i,hi,Finset.mem_filter.mpr ⟨hb,hd⟩⟩
      · rintro ⟨i,hi,hb⟩
        obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hb
        exact ⟨hb,(a i:ℤ),Finset.mem_image_of_mem _ hi,hd⟩
    have hh := neighborhood_ge S (N:ℤ) z hS hcardS
    rwa [hc,heq] at hh
  obtain ⟨g,hg,hgt⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hz : (1:ℤ)≤z := Int.le_floor.mpr (by exact_mod_cast hx)
  have hinfo (i : Fin m) := Finset.mem_filter.mp (hgt i)
  have hnonneg (i : Fin m) : 0≤g i := by
    have h := (Finset.mem_Ioo.mp (hinfo i).1).1
    omega
  let b (i : Fin m) := (g i).toNat
  have hbcast (i : Fin m) : (b i:ℤ)=g i := Int.toNat_of_nonneg (hnonneg i)
  refine ⟨a,b,ha,?_,ham,?_,?_⟩
  · intro i j h
    apply hg
    rw [← hbcast i,← hbcast j,h]
  · intro i
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp (hinfo i).1
    have hfloor : (z:ℝ)≤x := Int.floor_le x
    have hfloor' : x < (z:ℝ)+1 := Int.lt_floor_add_one x
    have hl : (z:ℝ)+1≤(g i:ℝ) := by
      exact_mod_cast (show z+1≤g i by omega)
    have hu : (g i:ℝ)<(z:ℝ)+3*(N:ℝ) := by exact_mod_cast hhi
    have hbr : (b i:ℝ)=(g i:ℝ) := by exact_mod_cast hbcast i
    exact ⟨by rw [hbr]; exact hfloor'.trans_le hl,
      by rw [hbr]; exact hu.trans_le (add_le_add_left hfloor _)⟩
  · intro i
    apply Int.natCast_dvd_natCast.mp
    rw [hbcast i]
    exact (hinfo i).2


/-- Unconditional closure on the f3 definition already on main. -/
theorem f3_eq_of_le_eleven (m : ℕ) (hm : m≤11) :
    Erdos650Three.f3 m=m := by
  apply le_antisymm (Erdos650Three.f3_le m)
  unfold Erdos650Three.f3
  apply le_csSup ⟨m,fun r hr => Erdos650Three.good_le hr⟩
  intro N A hA hcard x hx
  exact matching_of_card_le_eleven m N A hA hcard hm x hx

theorem f3_eleven : Erdos650Three.f3 11=11 :=
  f3_eq_of_le_eleven 11 (by decide)

#print axioms rectangle_impossible
#print axioms affine_rectangle_impossible
#print axioms eight_points_five_triples
#print axioms eight_points_five_pairs
#print axioms good_count_le_seven
#print axioms exceptional_good_count_le_five
#print axioms neighborhood_ge
#print axioms matching_of_card_le_eleven
#print axioms f3_eq_of_le_eleven
#print axioms f3_eleven
end Erdos650ElevenPairs
