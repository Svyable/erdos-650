import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

open Finset
open scoped BigOperators Pointwise
namespace Erdos650Three

def first (x a : ℤ) : ℤ := (x / a + 1) * a

lemma first_gt (x a : ℤ) (ha : 0 < a) : x < first x a := by
  unfold first
  nlinarith [Int.emod_add_mul_ediv x a, Int.emod_lt_of_pos x ha]

lemma first_le (x a : ℤ) (ha : 0 < a) : first x a ≤ x + a := by
  unfold first
  nlinarith [Int.emod_add_mul_ediv x a, Int.emod_nonneg x (ne_of_gt ha)]

lemma first_dvd (x a : ℤ) : a ∣ first x a := dvd_mul_left _ _

def good (N x a : ℤ) : Prop :=
  N < 2*a ∧ a < N ∧ x+3*N ≤ first x a+3*a

instance (N x a : ℤ) : Decidable (good N x a) := by unfold good; infer_instance

def indices (N x a : ℤ) : Finset (ℤ × ℤ) :=
  if 2*a < N then (Finset.range 5).image (fun k : ℕ => ((k:ℤ),(k:ℤ)+1))
  else if 2*a = N then (Finset.range 4).image (fun k : ℕ => ((k:ℤ),(k:ℤ)+1))
  else if a = N then {(0,1)}
  else if good N x a then {(0,1),(1,2),(0,2)}
  else {(0,1),(1,2),(2,3),(0,2),(1,3)}

lemma code_card (N x a : ℤ) : (indices N x a).card =
    if 2*a < N then 5 else if 2*a=N then 4 else if a=N then 1
    else if good N x a then 3 else 5 := by
  have hinj : Function.Injective (fun k : ℕ => ((k:ℤ),(k:ℤ)+1)) := by
    intro i j h
    have hh : (i:ℤ) = (j:ℤ) := congrArg Prod.fst h
    exact_mod_cast hh
  unfold indices
  split_ifs <;> simp [Finset.card_image_of_injective _ hinj]

lemma point_gt {x a i : ℤ} (ha : 0 < a) (hi : 0 ≤ i) :
    x < first x a+i*a := by
  have h := mul_nonneg hi ha.le
  linarith [first_gt x a ha]

lemma point_lt {x a N i : ℤ} (ha : 0 < a) (hi : (i+1)*a < 3*N) :
    first x a+i*a < x+3*N := by
  linarith [first_le x a ha]

lemma code_properties {N x a k l : ℤ} (ha : 0 < a) (haN : a ≤ N)
    (h : (k,l) ∈ indices N x a) :
    0 ≤ k ∧ k < l ∧
    (l=k+1 ∨ (l=k+2 ∧ N<2*a)) ∧
    x < first x a+k*a ∧ first x a+l*a < x+3*N := by
  unfold indices at h
  split_ifs at h with hsmall heq htop hgood
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hi' : (i:ℤ) < 5 := by exact_mod_cast Finset.mem_range.mp hi
    have hk := congrArg Prod.fst he
    have hl := congrArg Prod.snd he
    dsimp at hk hl
    subst k
    subst l
    refine ⟨by positivity, by omega, Or.inl rfl, point_gt ha (by positivity), ?_⟩
    apply point_lt ha
    have hmul := mul_le_mul_of_nonneg_right (show (i:ℤ)+1+1 ≤ 6 by omega) ha.le
    linarith
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hi' : (i:ℤ) < 4 := by exact_mod_cast Finset.mem_range.mp hi
    have hk := congrArg Prod.fst he
    have hl := congrArg Prod.snd he
    dsimp at hk hl
    subst k
    subst l
    refine ⟨by positivity, by omega, Or.inl rfl, point_gt ha (by positivity), ?_⟩
    apply point_lt ha
    have hmul := mul_le_mul_of_nonneg_right (show (i:ℤ)+1+1 ≤ 5 by omega) ha.le
    linarith
  · simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨by norm_num, by norm_num, Or.inl (by norm_num),point_gt ha (by norm_num), ?_⟩
    apply point_lt ha
    linarith
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      refine ⟨by norm_num,by norm_num,by omega,point_gt ha (by norm_num),?_⟩ <;>
      apply point_lt ha <;> norm_num <;> omega
  · have hfour : first x a+3*a < x+3*N := by
      unfold good at hgood
      omega
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      refine ⟨by norm_num,by norm_num,by omega,point_gt ha (by norm_num),?_⟩ <;>
      norm_num at * <;> linarith

def neigh (N x : ℤ) (S : Finset ℤ) : Finset ℤ :=
  (Finset.Ioo x (x+3*N)).filter (fun b => ∃ a ∈ S, a ∣ b)

def pairMap (x : ℤ) (v : Sigma (fun _ : ℤ => ℤ × ℤ)) : ℤ × ℤ :=
  (first x v.1+v.2.1*v.1,first x v.1+v.2.2*v.1)

lemma pairMap_inj {N x : ℤ} {S : Finset ℤ}
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) :
    Set.InjOn (pairMap x) (S.sigma (indices N x) : Set (Sigma (fun _ : ℤ => ℤ × ℤ))) := by
  intro ⟨a,k,l⟩ hv ⟨b,i,j⟩ hw he
  have hv' := Finset.mem_sigma.mp hv
  have hw' := Finset.mem_sigma.mp hw
  have ha := hS a hv'.1
  have hb := hS b hw'.1
  have hka := code_properties ha.1 ha.2 hv'.2
  have hib := code_properties hb.1 hb.2 hw'.2
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Prod.snd he
  change first x a+k*a = first x b+i*b at hfst
  change first x a+l*a = first x b+j*b at hsnd
  have hgap : l*a-k*a = j*b-i*b := by linarith
  have hab : a=b := by
    rcases hka.2.2.1 with hl | ⟨hl,ha2⟩ <;>
      rcases hib.2.2.1 with hj | ⟨hj,hb2⟩ <;>
      rw [hl,hj] at hgap <;> nlinarith
  subst b
  have hki : k=i := mul_right_cancel₀ (ne_of_gt ha.1) (by linarith)
  have hlj : l=j := mul_right_cancel₀ (ne_of_gt ha.1) (by linarith)
  subst i
  subst j
  rfl

lemma pair_count {N x : ℤ} {S : Finset ℤ}
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) :
    (∑ a ∈ S, (indices N x a).card) ≤ (neigh N x S).card.choose 2 := by
  let G := neigh N x S
  have hh : Set.MapsTo (pairMap x)
      (S.sigma (indices N x) : Set (Sigma (fun _ : ℤ => ℤ × ℤ)))
      ( ((G ×ˢ G).filter (fun z => z.1<z.2)) : Finset (ℤ×ℤ)) := by
    intro ⟨a,k,l⟩ hv
    have hm := Finset.mem_sigma.mp hv
    have ha := hS a hm.1
    obtain ⟨hk,hkl,_,hlo,hhi⟩ := code_properties ha.1 ha.2 hm.2
    have hxy : first x a+k*a < first x a+l*a := by
      have hh := mul_lt_mul_of_pos_right hkl ha.1
      linarith
    have hdvd (i : ℤ) : a ∣ first x a+i*a :=
      dvd_add (first_dvd x a) (dvd_mul_left _ _)
    have hx : first x a+k*a ∈ G := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Ioo.mpr ⟨hlo,hxy.trans hhi⟩,a,hm.1,hdvd k⟩
    have hy : first x a+l*a ∈ G := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Ioo.mpr ⟨hlo.trans hxy,hhi⟩,a,hm.1,hdvd l⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩
  have hh2 := Finset.card_le_card_of_injOn (pairMap x) hh (pairMap_inj hS)
  rw [Finset.card_sigma, Finset.card_product_filter_lt] at hh2
  exact hh2


def pay (N x : ℤ) (S : Finset ℤ) : ℕ :=
  ∑ a ∈ S, (indices N x a).card

lemma at_most_one_top (S : Finset ℤ) (N : ℤ) :
    (S.filter (fun a => a=N)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  simp only [Finset.mem_filter]
  intro a ha b hb
  omega

lemma at_most_one_half (S : Finset ℤ) (N : ℤ) :
    (S.filter (fun a => 2*a=N)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  simp only [Finset.mem_filter]
  intro a ha b hb
  omega

lemma base_payment {N x : ℤ} {S : Finset ℤ}
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) :
    3*S.card ≤ pay N x S + 2 := by
  have hp : ∀ a ∈ S, 3 ≤ (indices N x a).card + (if a=N then 2 else 0) := by
    intro a ha
    have hh := hS a ha
    rw [code_card]
    split_ifs <;> omega
  have h := Finset.sum_le_sum hp
  change (∑ a ∈ S, (_ : ℕ)) ≤ _ at h
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  rw [← Finset.sum_filter] at h
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  norm_cast at h
  unfold pay
  have ht := at_most_one_top S N
  omega

lemma strong_payment {N x : ℤ} {S : Finset ℤ}
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) :
    5*S.card ≤ pay N x S + 5 + 2*(S.filter (good N x)).card := by
  have hp : ∀ a ∈ S, 5 ≤ (indices N x a).card
      + (if a=N then 4 else 0) + (if 2*a=N then 1 else 0)
      + (if good N x a then 2 else 0) := by
    intro a ha
    have hh := hS a ha
    rw [code_card]
    split_ifs <;> omega
  have h := Finset.sum_le_sum hp
  change (∑ a ∈ S, (_ : ℕ)) ≤ _ at h
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at h
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  norm_cast at h
  unfold pay
  have ht := at_most_one_top S N
  have hh := at_most_one_half S N
  have he : (S.filter (fun a => good N x a)).card = (S.filter (good N x)).card := rfl
  omega

lemma product_image_bound (S : Finset ℤ) (f g : ℤ → ℤ)
    (hi : Set.InjOn (fun a => (f a,g a)) (S : Set ℤ)) :
    S.card ≤ (S.image f).card * (S.image g).card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn (fun a => (f a,g a))
    (fun a ha => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ ha⟩) hi

lemma full_product_image (S : Finset ℤ) (f g : ℤ → ℤ)
    (hi : Set.InjOn (fun a => (f a,g a)) (S : Set ℤ))
    (hc : (S.image f).card * (S.image g).card ≤ S.card) :
    ∀ u ∈ S.image f, ∀ v ∈ S.image g, ∃ a ∈ S, f a=u ∧ g a=v := by
  have he : S.image (fun a => (f a,g a)) = S.image f ×ˢ S.image g := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr (fun a ha => Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ ha⟩)
    · rwa [Finset.card_product,Finset.card_image_of_injOn hi]
  intro u hu v hv
  have hm : (u,v) ∈ S.image (fun a => (f a,g a)) := by
    rw [he]
    exact Finset.mem_product.mpr ⟨hu,hv⟩
  obtain ⟨a,ha,hab⟩ := Finset.mem_image.mp hm
  exact ⟨a,ha,congrArg Prod.fst hab,congrArg Prod.snd hab⟩

lemma affine_image_lower (L M R : Finset ℤ)
    (hL : L.Nonempty) (hM : M.Nonempty)
    (hf : ∀ u ∈ L, ∀ v ∈ M, 2*v-u ∈ R) :
    L.card+M.card-1 ≤ R.card := by
  let L' := L.image (fun u : ℤ => -u)
  let M' := M.image (fun v : ℤ => 2*v)
  have hli : Function.Injective (fun u : ℤ => -u) := by
    intro u v h; dsimp at h; omega
  have hmi : Function.Injective (fun v : ℤ => 2*v) := by
    intro u v h; dsimp at h; omega
  have hlc : L'.card=L.card := Finset.card_image_of_injective _ hli
  have hmc : M'.card=M.card := Finset.card_image_of_injective _ hmi
  have hln : L'.Nonempty := hL.image _
  have hmn : M'.Nonempty := hM.image _
  have hsum : L.card+M.card-1 ≤ (L'+M').card := by
    simpa only [hlc,hmc] using
      cauchy_davenport_add_of_linearOrder_isCancelAdd hln hmn
  apply hsum.trans
  apply Finset.card_le_card
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  simpa [sub_eq_add_neg,add_comm] using hf u hu v hv

lemma good_triples {N x : ℤ} {S : Finset ℤ}
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) (hg : (neigh N x S).card ≤ 8) :
    (S.filter (good N x)).card < 6 := by
  by_contra! h6
  let T := S.filter (good N x)
  let u : ℤ → ℤ := first x
  let v : ℤ → ℤ := fun a => first x a+a
  let w : ℤ → ℤ := fun a => first x a+2*a
  let L := T.image u
  let M := T.image v
  let R := T.image w
  have hloc : ∀ a ∈ T,
      x<u a ∧ u a<x+N ∧ x+N<v a ∧ v a<x+2*N ∧
      x+2*N<w a ∧ w a<x+3*N := by
    intro a ha
    obtain ⟨hs,hgood⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha0,haN⟩ := hS a hs
    obtain ⟨hmid,hat,hfour⟩ := hgood
    dsimp [u,v,w]
    have hl := first_le x a ha0
    have hh := first_gt x a ha0
    omega
  have hmem : ∀ a ∈ T, u a∈neigh N x S ∧ v a∈neigh N x S ∧ w a∈neigh N x S := by
    intro a ha
    have hsa := (Finset.mem_filter.mp ha).1
    have hh := hloc a ha
    have hN : 0<N := (hS a hsa).1.trans_le (hS a hsa).2
    refine ⟨?_,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hh.1,by omega⟩,a,hsa,first_dvd x a⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,hsa,
        dvd_add (first_dvd x a) (dvd_refl a)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,hsa,
        dvd_add (first_dvd x a) (dvd_mul_left _ _)⟩
  have hLM : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hz2
    have hla := hloc a ha
    have hlb := hloc b hb
    omega
  have hLR : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hz2
    have hla := hloc a ha
    have hlb := hloc b hb
    have hN : 0<N := (hS a (Finset.mem_filter.mp ha).1).1.trans_le
      (hS a (Finset.mem_filter.mp ha).1).2
    omega
  have hMR : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hz2
    have hla := hloc a ha
    have hlb := hloc b hb
    omega
  have htotal : L.card+M.card+R.card ≤ 8 := by
    have he : (L∪M∪R).card = L.card+M.card+R.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hLR,hMR⟩),
        Finset.card_union_of_disjoint hLM]
    have hsub : L∪M∪R ⊆ neigh N x S := by
      apply Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · exact Finset.image_subset_iff.mpr (fun a ha => (hmem a ha).1)
      · exact Finset.image_subset_iff.mpr (fun a ha => (hmem a ha).2.1)
      · exact Finset.image_subset_iff.mpr (fun a ha => (hmem a ha).2.2)
    have hc := Finset.card_le_card hsub
    omega
  have huvi : Set.InjOn (fun a => (u a,v a)) (T : Set ℤ) := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [u,v] at h1 h2
    omega
  have huv := product_image_bound T u v huvi
  have hwvi : Set.InjOn (fun a => (w a,v a)) (T : Set ℤ) := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [w,v] at h1 h2
    omega
  have hwv := product_image_bound T w v hwvi
  have huwi : Set.InjOn (fun a => (u a,w a)) (T : Set ℤ) := by
    intro a ha b hb he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [u,w] at h1 h2
    omega
  have huw := product_image_bound T u w huwi
  change T.card ≥ 6 at h6
  change T.card ≤ L.card*M.card at huv
  change T.card ≤ R.card*M.card at hwv
  change T.card ≤ L.card*R.card at huw
  have hl2 : 2 ≤ L.card := by
    by_contra! h
    interval_cases L.card <;> simp_all
    omega
  have hm2 : 2 ≤ M.card := by
    by_contra! h
    interval_cases M.card <;> simp_all
    omega
  have hr2 : 2 ≤ R.card := by
    by_contra! h
    interval_cases R.card <;> simp_all
    omega
  have hcounts : (L.card=2 ∧ M.card=3 ∧ R.card=3) ∨
      (L.card=3 ∧ M.card=2 ∧ R.card=3) ∨
      (L.card=3 ∧ M.card=3 ∧ R.card=2) := by
    by_cases hl : L.card=2
    · rw [hl] at huv huw
      exact Or.inl ⟨hl,by omega,by omega⟩
    · by_cases hm : M.card=2
      · rw [hm] at huv hwv
        exact Or.inr (Or.inl ⟨by omega,hm,by omega⟩)
      · have hr : R.card=2 := by omega
        rw [hr] at hwv huw
        exact Or.inr (Or.inr ⟨by omega,by omega,hr⟩)
  rcases hcounts with h | h | h
  · have hprod : (T.image u).card*(T.image v).card ≤ T.card := by
      change L.card*M.card ≤ T.card
      rw [h.1,h.2.1]; omega
    have hfull := full_product_image T u v huvi hprod
    have hl : L.Nonempty := Finset.card_pos.mp (by omega)
    have hm : M.Nonempty := Finset.card_pos.mp (by omega)
    have hcontra := affine_image_lower L M R hl hm (by
      intro a ha b hb
      obtain ⟨c,hc,hca,hcb⟩ := hfull a ha b hb
      have he : 2*b-a=w c := by dsimp [u,v,w] at *; omega
      rw [he]; exact Finset.mem_image_of_mem _ hc)
    omega
  · have hprod : (T.image u).card*(T.image v).card ≤ T.card := by
      change L.card*M.card ≤ T.card
      rw [h.1,h.2.1]; omega
    have hfull := full_product_image T u v huvi hprod
    have hl : L.Nonempty := Finset.card_pos.mp (by omega)
    have hm : M.Nonempty := Finset.card_pos.mp (by omega)
    have hcontra := affine_image_lower L M R hl hm (by
      intro a ha b hb
      obtain ⟨c,hc,hca,hcb⟩ := hfull a ha b hb
      have he : 2*b-a=w c := by dsimp [u,v,w] at *; omega
      rw [he]; exact Finset.mem_image_of_mem _ hc)
    omega
  · have hprod : (T.image w).card*(T.image v).card ≤ T.card := by
      change R.card*M.card ≤ T.card
      rw [h.2.2,h.2.1]; omega
    have hfull := full_product_image T w v hwvi hprod
    have hr : R.Nonempty := Finset.card_pos.mp (by omega)
    have hm : M.Nonempty := Finset.card_pos.mp (by omega)
    have hcontra := affine_image_lower R M L hr hm (by
      intro a ha b hb
      obtain ⟨c,hc,hca,hcb⟩ := hfull a ha b hb
      have he : 2*b-a=u c := by dsimp [u,v,w] at *; omega
      rw [he]; exact Finset.mem_image_of_mem _ hc)
    omega

theorem neigh_card_ge {N x : ℤ} {S : Finset ℤ}
    (hS : ∀ a ∈ S, 0<a ∧ a≤N) (hs : S.card≤9) :
    S.card ≤ (neigh N x S).card := by
  by_contra! hlt
  have hpay : pay N x S ≤ (neigh N x S).card.choose 2 := pair_count hS
  have hbase := base_payment (x:=x) hS
  have hg : (neigh N x S).card≤8 := by omega
  have hcheck : ∀ s g : Fin 10,
      (g:ℕ)<(s:ℕ) → 3*(s:ℕ) ≤ (g:ℕ).choose 2 + 2 →
      (s:ℕ)=9 ∧ (g:ℕ)=8 := by decide
  have hbound : 3*S.card ≤ (neigh N x S).card.choose 2 + 2 := by omega
  have hres := hcheck ⟨S.card,by omega⟩ ⟨(neigh N x S).card,by omega⟩ hlt hbound
  change S.card=9 ∧ (neigh N x S).card=8 at hres
  obtain ⟨hs9,hg8⟩ := hres
  rw [hg8] at hpay
  rw [show Nat.choose 8 2 = 28 by decide] at hpay
  have hstrong := strong_payment (x:=x) hS
  have hgood := good_triples hS hg
  omega


/-- Exact length-3N version of the formal-conjectures matching function. -/
noncomputable def f3 (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

theorem matching_nine_int (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=9) (x : ℤ) :
    ∃ f : A → ℤ, Function.Injective f ∧
      ∀ a : A, f a ∈ Finset.Ioo x (x+3*(N:ℤ)) ∧ (a.val:ℤ)∣f a := by
  let t : A → Finset ℤ := fun a => (Finset.Ioo x (x+3*(N:ℤ))).filter
    (fun b => (a.val:ℤ) ∣ b)
  have hh : ∀ S : Finset A, S.card≤(S.biUnion t).card := by
    intro S
    let S' := S.image (fun a : A => (a.val:ℤ))
    have hinj : Function.Injective (fun a : A => (a.val:ℤ)) := by
      intro a b h
      have hh : (a.val:ℤ) = (b.val:ℤ) := h
      exact Subtype.ext (by exact_mod_cast hh)
    have hs : S'.card=S.card := Finset.card_image_of_injective _ hinj
    have hle : S.card≤9 := by
      have h := Finset.card_le_univ S
      simpa [hcard] using h
    have hpos : ∀ a ∈ S', 0<a ∧ a≤(N:ℤ) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have h := Finset.mem_Icc.mp (hA b.property)
      exact ⟨by exact_mod_cast h.1.trans_lt' (by decide : 0<1),by exact_mod_cast h.2⟩
    have he : S.biUnion t = neigh (N:ℤ) x S' := by
      ext b
      simp [t,neigh,S',Finset.mem_biUnion]
      aesop
    rw [he,←hs]
    exact neigh_card_ge hpos (by omega)
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
  exact ⟨f,hf,fun a => Finset.mem_filter.mp (hmem a)⟩

theorem matching_nine_real (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=9) (x : ℝ) (hx : 1≤x) :
    ∃ a b : Fin 9 → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i∈A) ∧ (∀ i, (b i:ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i∣b i) := by
  classical
  obtain ⟨f,hf,hm⟩ := matching_nine_int N A hA hcard ⌊x⌋
  let e : Fin 9 ≃ A := Fintype.equivOfCardEq (by simp [hcard])
  have hmem (i : Fin 9) := (Finset.mem_Ioo.mp (hm (e i)).1)
  have hlo (i : Fin 9) : x < (f (e i):ℝ) := by
    have h1 : (⌊x⌋:ℝ)+1 ≤ (f (e i):ℝ) := by
      exact_mod_cast (show ⌊x⌋+1 ≤ f (e i) from (hmem i).1)
    linarith [Int.lt_floor_add_one x]
  have hpos (i : Fin 9) : 0≤f (e i) := by
    have hh := hlo i
    have h : (0:ℝ) ≤ f (e i) := by linarith
    exact_mod_cast h
  refine ⟨fun i => (e i).val, fun i => (f (e i)).toNat, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    exact e.injective (Subtype.ext he)
  · intro i j he
    apply e.injective
    apply hf
    have hh : ((f (e i)).toNat:ℤ) = ((f (e j)).toNat:ℤ) := by exact_mod_cast he
    simpa only [Int.toNat_of_nonneg (hpos i),Int.toNat_of_nonneg (hpos j)] using hh
  · exact fun i => (e i).property
  · intro i
    have hcast : ((f (e i)).toNat:ℝ) = (f (e i):ℝ) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (hpos i)]
    rw [hcast]
    refine ⟨hlo i,?_⟩
    have h1 : (f (e i):ℝ) < (⌊x⌋:ℝ)+3*(N:ℝ) := by
      exact_mod_cast (hmem i).2
    linarith [Int.floor_le x]
  · intro i
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (hpos i)]
    exact (hm (e i)).2

theorem f3_nine : f3 9 = 9 := by
  unfold f3
  have hupper : ∀ r ∈ {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = 9 →
      ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
        (∀ i, a i∈A) ∧ (∀ i, (b i:ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧ (∀ i, a i∣b i)}, r≤9 := by
    intro r hr
    obtain ⟨a,b,ha,hb,hA,hB,hd⟩ := hr 9 (Finset.Icc 1 9) (by rfl) (by decide) 1 le_rfl
    have hsub : Finset.image a Finset.univ ⊆ Finset.Icc 1 9 :=
      Finset.image_subset_iff.mpr (fun i _ => hA i)
    have hh := Finset.card_le_card hsub
    simpa [Finset.card_image_of_injective _ ha] using hh
  apply le_antisymm
  · exact csSup_le' hupper
  · apply le_csSup ⟨9,hupper⟩
    exact matching_nine_real

#print axioms neigh_card_ge
#print axioms matching_nine_int
#print axioms matching_nine_real
#print axioms f3_nine

end Erdos650Three
