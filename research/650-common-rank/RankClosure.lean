import CommonRank
import Mathlib

open Finset
open scoped BigOperators
namespace F3RankClosure

/-- Cross intersections are charged at most once to each outside row. -/
theorem inter_union_budget {α β : Type*} [DecidableEq β] (S : Finset α)
    (M : α → Finset β) (A : Finset β) (h : ∀ i∈S,(A ∩ M i).card≤1) :
    (A ∩ S.biUnion M).card≤S.card := by
  classical
  rw [Finset.inter_biUnion]
  calc
    _ ≤ ∑ i∈S,(A ∩ M i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈S,1 := Finset.sum_le_sum h
    _ = _ := by simp

/-- Each pair of distinct rows may share at most one mark. -/
theorem pair_union_budget {α β : Type*} [DecidableEq β]
    (M : α → Finset β) (h : ℕ) (hc : ∀ i,(M i).card=h)
    (hp : ∀ i j,i≠j → (M i ∩ M j).card≤1) (S : Finset α) :
    S.card*h≤(S.biUnion M).card+S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.biUnion_insert]
    have hcost := inter_union_budget S M (M i)
      (fun j hj=>hp i j (fun e=>hi (e.symm ▸ hj)))
    have hsum := Finset.card_union_add_card_inter (M i) (S.biUnion M)
    rw [hc] at hsum
    have hch : (S.card+1).choose 2=S.card.choose 2+S.card := by
      rw [Nat.choose_succ_succ]
      simp [Nat.choose_one_right,add_comm]
    rw [hch,add_mul]
    omega

/-- The closed-set obstruction, for any family size. -/
theorem closed_union_budget {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (M : α → Finset β) (h : ℕ) (hc : ∀ i,(M i).card=h)
    (hp : ∀ i j,i≠j → (M i ∩ M j).card≤1) (C : Finset α)
    (hclosed : ∀ i∉C,(M i ∩ C.biUnion M).card≤1) :
    Fintype.card α*h ≤ ((univ : Finset α).biUnion M).card+
      C.card.choose 2+(Fintype.card α-C.card).choose 2+(Fintype.card α-C.card) := by
  classical
  let D := (univ : Finset α) \ C
  have hD : D.card+C.card=Fintype.card α := by
    simpa [D] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  have hcross : (C.biUnion M ∩ D.biUnion M).card≤D.card :=
    inter_union_budget D M (C.biUnion M) (fun i hi=>by
      rw [Finset.inter_comm]
      exact hclosed i (Finset.mem_sdiff.mp hi).2)
  have h1 := pair_union_budget M h hc hp C
  have h2 := pair_union_budget M h hc hp D
  have hfull : C.biUnion M ∪ D.biUnion M = (univ : Finset α).biUnion M := by
    ext x
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨i,_,hm⟩|⟨i,_,hm⟩) <;> exact ⟨i,hm⟩
    · rintro ⟨i,hm⟩
      by_cases hi : i∈C
      · exact Or.inl ⟨i,hi,hm⟩
      · exact Or.inr ⟨i,by simp [D,hi],hm⟩
  have hcard := Finset.card_union_add_card_inter (C.biUnion M) (D.biUnion M)
  rw [hfull] at hcard
  have hm : Fintype.card α*h=C.card*h+D.card*h := by rw [←hD,add_mul,add_comm]
  have hd : D.card=Fintype.card α-C.card := by omega
  rw [←hd,hm]
  omega

/-- Five rows with four marks and at most twelve total marks cannot
have a proper closed set containing at least two rows. -/
theorem five_four_extend {β : Type*} [DecidableEq β]
    (M : Fin 5 → Finset β) (hc : ∀ i,(M i).card=4)
    (hp : ∀ i j,i≠j → (M i ∩ M j).card≤1)
    (ht : ((univ : Finset (Fin 5)).biUnion M).card≤12)
    (C : Finset (Fin 5)) (hlo : 2≤C.card) (hhi : C.card≤4) :
    ∃ i∉C,1<(M i ∩ C.biUnion M).card := by
  classical
  by_contra hn
  push Not at hn
  have hh := closed_union_budget M 4 hc hp C hn
  rw [Fintype.card_fin] at hh
  have hcases : C.card=2 ∨ C.card=3 ∨ C.card=4 := by omega
  rcases hcases with he|he|he <;> rw [he] at hh <;> norm_num [Nat.choose] at hh <;> omega

/-- An intersecting pair exists when twenty incidences use at most twelve marks. -/
theorem five_four_seed {β : Type*} [DecidableEq β]
    (M : Fin 5 → Finset β) (hc : ∀ i,(M i).card=4)
    (ht : ((univ : Finset (Fin 5)).biUnion M).card≤12) :
    ∃ i j : Fin 5,i≠j ∧ (M i ∩ M j).Nonempty := by
  classical
  by_contra hn
  have hd : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint M := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact hn ⟨i,j,hij,x,Finset.mem_inter.mpr ⟨hxi,hxj⟩⟩
  rw [Finset.card_biUnion hd] at ht
  simp [hc] at ht

end F3RankClosure

#print axioms F3RankClosure.inter_union_budget
#print axioms F3RankClosure.pair_union_budget
#print axioms F3RankClosure.closed_union_budget
#print axioms F3RankClosure.five_four_extend
#print axioms F3RankClosure.five_four_seed
