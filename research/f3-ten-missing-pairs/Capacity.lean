/-
Copyright (c) 2026 Sven Hardy Benson.
Released under the MIT license; see LICENSE.original in this directory.
-/
import F3Nine
import DistinctGap
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650.F3Ten
open Finset
open scoped BigOperators

def slotPair (x : ℤ) (v : Σ _a : ℤ, ℤ × ℤ) : ℤ × ℤ :=
  (low x v.1 v.2, high x v.1 v.2)

def selectedPairs (N x : ℤ) (S : Finset ℤ) : Finset (ℤ × ℤ) :=
  (S.sigma (slots N x)).image (slotPair x)

theorem selectedPairs_card (N x : ℤ) (S : Finset ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) :
    (selectedPairs N x S).card = ∑ a ∈ S, (slots N x a).card := by
  unfold selectedPairs
  rw [Finset.card_image_of_injOn, Finset.card_sigma]
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
  obtain ⟨ha,hi⟩ := Finset.mem_sigma.mp ha
  obtain ⟨hb,hj⟩ := Finset.mem_sigma.mp hb
  have h := ordered_pair_injective (hS a ha).1 (hS a ha).2
    (hS b hb).1 (hS b hb).2 hi hj (congrArg Prod.fst he) (congrArg Prod.snd he)
  rcases h with ⟨rfl,rfl⟩
  rfl

theorem selectedPairs_valid (N x : ℤ) (S : Finset ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) :
    ∀ p ∈ selectedPairs N x S,
      p.1 ∈ neighbors N x S ∧ p.2 ∈ neighbors N x S ∧ p.1 < p.2 := by
  intro p hp
  obtain ⟨⟨a,i⟩,hai,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ha,hi⟩ := Finset.mem_sigma.mp hai
  have hb : x < low x a i ∧ low x a i < high x a i ∧ high x a i < x+3*N :=
    slot_bounds hi (hS a ha).1 (hS a ha).2
  obtain ⟨hlo,hlh,hhi⟩ := hb
  have hd := slot_dvd x a i
  dsimp only [slotPair]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo,by omega⟩,a,ha,hd.1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,hhi⟩,a,ha,hd.2⟩,hlh⟩

/-- Count strictly ordered pairs by adjoining their reverses. -/
theorem ordered_pair_budget (G : Finset ℤ) (Q : Finset (ℤ × ℤ))
    (hQ : ∀ p ∈ Q, p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 < p.2) :
    2 * Q.card ≤ G.card * (G.card - 1) := by
  let R := Q.image Prod.swap
  have hd : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro p hp hr
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hr
    have h1 := (hQ p hp).2.2
    have h2 := (hQ q hq).2.2
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp at he1 he2
    omega
  have hs : Q ∪ R ⊆ G.offDiag := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_offDiag.mpr ⟨(hQ p hp).1,(hQ p hp).2.1,
        ne_of_lt (hQ p hp).2.2⟩
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_offDiag.mpr ⟨(hQ q hq).2.1,(hQ q hq).1,
        (ne_of_lt (hQ q hq).2.2).symm⟩
  have hc := Finset.card_le_card hs
  have hr : R.card = Q.card := Finset.card_image_of_injective _ (by
    intro p q h
    have hh := congrArg Prod.swap h
    simpa using hh)
  rw [Finset.card_union_of_disjoint hd,hr,Finset.offDiag_card] at hc
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Every independently certified unusable pair consumes one unit of the
same finite pair capacity as a selected slot. -/
theorem selected_pair_capacity_with_missing (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) (W : Finset (ℤ × ℤ))
    (hW : ∀ p ∈ W,
      p.1 ∈ neighbors N x S ∧ p.2 ∈ neighbors N x S ∧ p.1 < p.2)
    (hmiss : ∀ p ∈ W, ∀ a ∈ S, ∀ i ∈ slots N x a,
      (low x a i,high x a i) ≠ p) :
    2 * ((∑ a ∈ S, (slots N x a).card) + W.card) ≤
      (neighbors N x S).card * ((neighbors N x S).card - 1) := by
  let P := selectedPairs N x S
  have hd : Disjoint P W := by
    apply Finset.disjoint_left.mpr
    intro p hp hw
    obtain ⟨⟨a,i⟩,hai,he⟩ := Finset.mem_image.mp hp
    obtain ⟨ha,hi⟩ := Finset.mem_sigma.mp hai
    exact hmiss p hw a ha i hi he
  have hb := ordered_pair_budget (neighbors N x S) (P ∪ W) (by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact selectedPairs_valid N x S hS p hp
    · exact hW p hp)
  rw [Finset.card_union_of_disjoint hd] at hb
  have hc : P.card = ∑ a ∈ S, (slots N x a).card := selectedPairs_card N x S hS
  rwa [hc] at hb

/-- Nine points spanning less than 3N have at least three adjacent pairs
whose gap is less than N/2. No choice of half-open bins is needed. -/
theorem three_short_pairs (G : Finset ℤ) (N x : ℤ) (hN : 0 < N)
    (hg : G.card = 9) (hG : ∀ z ∈ G, x < z ∧ z < x + 3*N) :
    ∃ W : Finset (ℤ × ℤ), 3 ≤ W.card ∧
      ∀ p ∈ W, p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 < p.2 ∧ 2*(p.2-p.1) < N := by
  classical
  let f := G.orderEmbOfFin hg
  let gap (i : Fin 8) : ℤ := f i.succ - f i.castSucc
  have hpos (i : Fin 8) : 0 < gap i := by
    have h := f.strictMono (show i.castSucc < i.succ by
      change i.val < i.val + 1
      omega)
    dsimp [gap]
    omega
  have htel : (∑ i : Fin 8, gap i) = f 8 - f 0 := by
    norm_num [Fin.sum_univ_succ, gap]; ring
  have hspan : f 8 - f 0 < 3*N := by
    have h0 := hG (f 0) (G.orderEmbOfFin_mem hg 0)
    have h8 := hG (f 8) (G.orderEmbOfFin_mem hg 8)
    omega
  let J : Finset (Fin 8) := Finset.univ.filter fun i => 2*gap i < N
  let K : Finset (Fin 8) := Finset.univ.filter fun i => ¬ 2*gap i < N
  have hj : 3 ≤ J.card := by
    by_contra! hbad
    have hcount := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 8))) (fun i => 2*gap i < N)
    change J.card + K.card = 8 at hcount
    have hk : 6 ≤ K.card := by omega
    have hsum : (K.card : ℤ)*N ≤ ∑ i : Fin 8, 2*gap i := by
      calc
        _ = ∑ _i ∈ K, N := by simp
        _ ≤ ∑ i ∈ K, 2*gap i := by
          apply Finset.sum_le_sum
          intro i hi
          have h := (Finset.mem_filter.mp hi).2
          omega
        _ ≤ ∑ i : Fin 8, 2*gap i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
          intro i _ _
          have h := hpos i
          omega
    rw [← Finset.mul_sum,htel] at hsum
    have hk' : (6 : ℤ) ≤ K.card := by exact_mod_cast hk
    nlinarith
  let pair (i : Fin 8) : ℤ × ℤ := (f i.castSucc, f i.succ)
  have hinj : Function.Injective pair := by
    intro i j he
    have h := f.injective (congrArg Prod.fst he)
    apply Fin.ext
    exact congrArg (fun z : Fin 9 => z.val) h
  refine ⟨J.image pair, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ hinj]
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hshort := (Finset.mem_filter.mp hi).2
    have hlt := hpos i
    exact ⟨G.orderEmbOfFin_mem hg i.castSucc,G.orderEmbOfFin_mem hg i.succ,
      by dsimp [pair,gap] at *; omega, hshort⟩

/-- Transport the distinct-gap nine-point theorem to actual multiples
in the same open interval. -/
theorem good_triples_nine (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) (hg : (neighbors N x S).card = 9) :
    (S.filter (Good N x)).card ≤ 6 := by
  let G := neighbors N x S
  let L := G.filter (· ≤ x+N)
  let M := (G.filter (fun b => x+N < b)).filter (· ≤ x+2*N)
  let R := (G.filter (fun b => x+N < b)).filter (fun b => ¬ b ≤ x+2*N)
  let f (a : ℤ) : ℤ × ℤ := (first x a,first x a+a)
  let P := (S.filter (Good N x)).image f
  have hsize : L.card + M.card + R.card = 9 := by
    have h1 := Finset.card_filter_add_card_filter_not (s:=G) (·≤x+N)
    have h2 := Finset.card_filter_add_card_filter_not
      (s:=G.filter (fun b=>x+N<b)) (·≤x+2*N)
    have h3 : G.filter (fun b=>¬ b≤x+N) = G.filter (fun b=>x+N<b) := by
      ext b; simp [not_le]
    rw [h3] at h1
    change L.card + _ = G.card at h1
    change M.card + R.card = _ at h2
    change G.card = 9 at hg
    omega
  have hinfo (a : ℤ) (ha : a ∈ S.filter (Good N x)) :
      (f a).1 ∈ L ∧ (f a).2 ∈ M ∧ 2*(f a).2-(f a).1 ∈ R := by
    obtain ⟨haS,haG⟩ := Finset.mem_filter.mp ha
    have h := hS a haS
    obtain ⟨hlo,hhi⟩ := first_bounds x a h.1
    unfold Good at haG
    have h0 : first x a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hlo,by omega⟩,a,haS,first_dvd _ _⟩
    have h1 : first x a+a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,haS,
        Int.dvd_add (first_dvd _ _) (Int.dvd_refl _)⟩
    have h2 : first x a+2*a ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,a,haS,
        Int.dvd_add (first_dvd _ _) (Int.dvd_mul_left _ _)⟩
    have he : 2*(f a).2-(f a).1 = first x a+2*a := by dsimp [f]; ring
    rw [he]
    unfold f L M R
    simp only [Finset.mem_filter]
    exact ⟨⟨h0,by omega⟩,⟨⟨h1,by omega⟩,by omega⟩,
      ⟨⟨h2,by omega⟩,by omega⟩⟩
  have hsub : P ⊆ L ×ˢ M := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hinfo a ha).1,(hinfo a ha).2.1⟩
  have hAP : ∀ p ∈ P, 2*p.2-p.1 ∈ R := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact (hinfo a ha).2.2
  have hgap : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) ↑P := by
    intro p hp q hq he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    have hab : a = b := by dsimp [f] at he; omega
    subst b
    rfl
  have hc : P.card = (S.filter (Good N x)).card :=
    Finset.card_image_of_injective _ (by
      intro a b he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp [f] at h1 h2
      omega)
  rw [← hc]
  exact distinct_gap_nine_points L M R (by omega) P hsub hAP hgap

#print axioms selectedPairs_card
#print axioms selectedPairs_valid
#print axioms ordered_pair_budget
#print axioms selected_pair_capacity_with_missing
#print axioms three_short_pairs
#print axioms good_triples_nine
end Erdos650.F3Ten
