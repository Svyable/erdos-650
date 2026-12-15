/-
Copyright (c) 2026 Sven Hardy Benson.
Released under the MIT license; see LICENSE.original in this directory.
-/
import Capacity
import GapWitnesses

set_option autoImplicit false
set_option warningAsError true

namespace Erdos650.F3Ten
open Finset
open scoped BigOperators

/-- A small label forces four unavailable positions in the actual pair set,
without any restriction on the number of labels or neighbors. -/
theorem pair_capacity_defect_of_small (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) (a : ℤ) (ha : a ∈ S)
    (hsmall : 2*a < N) :
    2*((∑ b ∈ S, (slots N x b).card)+4) ≤
      (neighbors N x S).card*((neighbors N x S).card-1) := by
  obtain ⟨W,hw,hW⟩ := four_missing_small N x S a ha (hS a ha).1 hsmall
  have hcap := selected_pair_capacity_with_missing S N x hS W
    (fun p hp => ⟨(hW p hp).1,(hW p hp).2.1,(hW p hp).2.2.1⟩) (by
      intro p hp b hb i hi he
      apply (hW p hp).2.2.2
      have hl := congrArg Prod.fst he
      have hu := congrArg Prod.snd he
      dsimp only at hl hu
      simpa only [hl,hu] using slot_potential (hS b hb).1 (hS b hb).2 hi)
  simpa only [hw] using hcap

/-- The small-label obstruction improves the coarse quadratic neighborhood
bound by eight units. This statement is independent of the ten-label case. -/
theorem quadratic_neighbor_bound_of_small (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) (a : ℤ) (ha : a ∈ S)
    (hsmall : 2*a < N) :
    6*S.card+4 ≤ (neighbors N x S).card*((neighbors N x S).card-1) := by
  have hcap := pair_capacity_defect_of_small S N x hS a ha hsmall
  have hbase := sum_base S N x hS
  have hn : (S.filter (· = N)).card ≤ 1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    have h1 := (Finset.mem_filter.mp hb).2
    have h2 := (Finset.mem_filter.mp hc).2
    omega)
  omega

/-- The last Hall obstruction for ten labels is impossible. Both the selected
slots and the missing pairs are counted on the same actual neighborhood. -/
theorem ten_neighborhood_impossible (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) (hs : S.card = 10)
    (hg : (neighbors N x S).card = 9) : False := by
  classical
  let P := ∑ a ∈ S, (slots N x a).card
  have hgood := good_triples_nine S N x hS hg
  have hn : (S.filter (· = N)).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega)
  have hh : (S.filter (fun a => 2*a = N)).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega)
  have hcost := sum_cost S N x hS
  change P + 2*(S.filter (Good N x)).card + 4*(S.filter (· = N)).card +
    (S.filter (fun a => 2*a = N)).card = 5*S.card at hcost
  have hp : 33 ≤ P := by omega
  by_cases hsmall : ∃ a ∈ S, 2*a < N
  · obtain ⟨a,ha,hsmall⟩ := hsmall
    have hcap := pair_capacity_defect_of_small S N x hS a ha hsmall
    rw [hg] at hcap
    change 2*(P+4) ≤ 9*(9-1) at hcap
    omega
  · have hlarge : ∀ a ∈ S, N ≤ 2*a := by
      intro a ha
      by_contra! h
      exact hsmall ⟨a,ha,h⟩
    have hN : 0 < N := by
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have h := hS a ha
      omega
    obtain ⟨W,hw,hW⟩ := three_short_pairs (neighbors N x S) N x hN hg (by
      intro z hz
      exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hz).1)
    have hmiss : ∀ p ∈ W, ∀ a ∈ S, ∀ i ∈ slots N x a,
        (low x a i,high x a i) ≠ p := by
      intro p hp a ha i hi he
      have hl := congrArg Prod.fst he
      have hu := congrArg Prod.snd he
      dsimp only at hl hu
      have hwidth : p.2-p.1 = i.2*a := by unfold high at hu; omega
      have hshort := (hW p hp).2.2.2
      have hbig := hlarge a ha
      have hapos := (hS a ha).1
      obtain ⟨hiw,_⟩ := slot_width hi hapos (hS a ha).2
      rcases hiw with hiw | hiw <;> rw [hiw] at hwidth <;> omega
    by_cases hhalf : ∃ a ∈ S, 2*a = N
    · obtain ⟨a,ha,hhalf⟩ := hhalf
      obtain ⟨u,v,hu,hv,huv,hlong,hbad⟩ :=
        missing_half N x S a ha (hS a ha).1 hhalf
      have hnot : (u,v) ∉ W := by
        intro hm
        have h := (hW (u,v) hm).2.2.2
        dsimp only at h
        omega
      have hcap := selected_pair_capacity_with_missing S N x hS (insert (u,v) W)
        (by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact ⟨hu,hv,huv⟩
          · exact ⟨(hW p hp).1,(hW p hp).2.1,(hW p hp).2.2.1⟩) (by
          intro p hp b hb i hi he
          rcases Finset.mem_insert.mp hp with rfl | hp
          · apply hbad
            have hl := congrArg Prod.fst he
            have hh := congrArg Prod.snd he
            dsimp only at hl hh
            simpa only [hl,hh] using slot_potential (hS b hb).1 (hS b hb).2 hi
          · exact hmiss p hp b hb i hi he)
      rw [hg,Finset.card_insert_of_notMem hnot] at hcap
      change 2*(P+(W.card+1)) ≤ 9*(9-1) at hcap
      omega
    · have hzero : (S.filter (fun a => 2*a = N)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hhalf ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
      have hcap := selected_pair_capacity_with_missing S N x hS W
        (fun p hp => ⟨(hW p hp).1,(hW p hp).2.1,(hW p hp).2.2.1⟩) hmiss
      rw [hg] at hcap
      change 2*(P+W.card) ≤ 9*(9-1) at hcap
      omega

/-- Hall's inequality for every set of at most ten positive labels at most N,
in the integer open interval (x,x+3N). -/
theorem neighborhood_ge_ten (S : Finset ℤ) (N x : ℤ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) (hs : S.card ≤ 10) :
    S.card ≤ (neighbors N x S).card := by
  let g := (neighbors N x S).card
  let s := S.card
  let P := ∑ a ∈ S, (slots N x a).card
  have hcap : 2*P ≤ g*(g-1) := selected_pair_capacity S N x hS
  have hbase : 3*s ≤ P+2*(S.filter (· = N)).card := sum_base S N x hS
  have hn : (S.filter (· = N)).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega)
  have hh : (S.filter (fun a => 2*a = N)).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega)
  by_contra! hbad
  change g < s at hbad
  change s ≤ 10 at hs
  have hgcases : g=0∨g=1∨g=2∨g=3∨g=4∨g=5∨g=6∨g=7∨g=8∨g=9 := by omega
  rcases hgcases with hg0|hg0|hg0|hg0|hg0|hg0|hg0|hg0|hg0|hg0
  all_goals try {rw [hg0] at hcap; omega}
  · have hgood := good_triples S N x hS hg0
    have hsum := sum_cost S N x hS
    change P+2*(S.filter (Good N x)).card+4*(S.filter (· = N)).card+
      (S.filter (fun a => 2*a = N)).card=5*s at hsum
    rw [hg0] at hcap
    omega
  · exact ten_neighborhood_impossible S N x hS (by change s=10; omega) hg0

#print axioms pair_capacity_defect_of_small
#print axioms quadratic_neighbor_bound_of_small
#print axioms ten_neighborhood_impossible
#print axioms neighborhood_ge_ten
end Erdos650.F3Ten

namespace Erdos650
/-- Perfect matching for every `m ≤ 10`: the Hall condition is exactly
`neighborhood_ge` applied to every subset (whose cardinality is `≤ m ≤ 10`),
transported from the integer interval `(⌊x⌋, ⌊x⌋ + 3N)` to `(x, x + 3N)`. -/
theorem matching_of_card_le_ten (m N : ℕ) (hm : m ≤ 10) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=m)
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
    have hcardS : S.card≤10 := by
      rw [hc]
      exact le_trans (by simpa using Finset.card_le_univ s) hm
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
    have hh := F3Ten.neighborhood_ge_ten S (N:ℤ) z hS hcardS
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

theorem ten_matching (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card=10)
    (x : ℝ) (hx : 1≤x) :
    ∃ a b : Fin 10 → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i ∣ b i) :=
  matching_of_card_le_ten 10 N (by decide) A hA hcard x hx

/-- End-to-end assembly: `f₃(m) = m` for every `m ≤ 10`, for the open
interval `(x, x + 3N)`, `x ≥ 1`, `A ⊆ {1, …, N}`, `|A| = m`. -/
theorem f3_eq_of_le_ten (m : ℕ) (hm : m ≤ 10) : f3 m = m := by
  let S : Set ℕ := {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card=m →
    ∀ x : ℝ, 1≤x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x+3*(N:ℝ))) ∧
      (∀ i, a i ∣ b i)}
  have h9 : m∈S := fun N A hA hcard x hx =>
    matching_of_card_le_ten m N hm A hA hcard x hx
  have hb : ∀ r∈S,r≤m := by
    intro r hr
    obtain ⟨a,b,ha,hbi,ham,hbm,hd⟩ :=
      hr m (Finset.Icc 1 m) (fun _ h=>h) (by simp) 1 (by simp)
    have hh : (Finset.univ.image a) ⊆ Finset.Icc 1 m := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact ham i
    have h := Finset.card_le_card hh
    rw [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin] at h
    refine h.trans_eq ?_
    simp
  change sSup S = m
  exact le_antisymm (csSup_le ⟨m,h9⟩ hb) (le_csSup ⟨m,hb⟩ h9)

theorem f3_ten : f3 10 = 10 := f3_eq_of_le_ten 10 (by decide)

#print axioms matching_of_card_le_ten
#print axioms ten_matching
#print axioms f3_eq_of_le_ten
#print axioms f3_ten
end Erdos650
