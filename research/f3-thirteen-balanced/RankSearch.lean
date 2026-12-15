import RankCertificate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Erdos650Twelve.BalancedRank

/-- Ordered AP triples from successive center rows satisfy compatibility. -/
theorem compatible_of_realizes (x : Nat → Int) (A B : List Triple)
    (hs : ∀ i j : Nat, i<j → j<12 → x i<x j)
    (hA : ∀ p∈A, p.1<12 ∧ p.2.2<12)
    (hB : ∀ p∈B, p.1<12 ∧ p.2.2<12 ∧ p.2.1<12)
    (hmid : ∀ p∈A, ∀ q∈B, p.2.1<q.2.1)
    (hr : Realizes x (A++B)) : compatible A B=true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  apply decide_eq_true
  by_cases hl : p.1<q.1
  · exact Or.inl hl
  · apply Or.inr
    apply Classical.byContradiction
    intro hh
    have hpx : x q.1≤x p.1 := by
      rcases Nat.lt_or_eq_of_le (show q.1≤p.1 by omega) with he|he
      · exact Int.le_of_lt (hs _ _ he (hA p hp).1)
      · simp [he]
    have hpz : x q.2.2≤x p.2.2 := by
      rcases Nat.lt_or_eq_of_le (show q.2.2≤p.2.2 by omega) with he|he
      · exact Int.le_of_lt (hs _ _ he (hA p hp).2)
      · simp [he]
    have hm := hs _ _ (hmid p hp q hq) (hB q hq).2.2
    have h1 := hr.1 p (List.mem_append.mpr (Or.inl hp))
    have h2 := hr.1 q (List.mem_append.mpr (Or.inr hq))
    omega

theorem count_append (A B : List Triple) :
    leftCount (A++B)=leftCount A+leftCount B ∧
    rightCount (A++B)=rightCount A+rightCount B := by
  simp [leftCount,rightCount,List.filter_append]

/-- A trace through the finite search is witnessed by four actual rows.
The exact missing-cell totals are three on both sides. -/
theorem search_complete (A B C D : List Triple)
    (hA : A∈choices 4) (hB : B∈choices 5)
    (hC : C∈choices 6) (hD : D∈choices 7)
    (he : leftCount A+leftCount B+leftCount C+leftCount D=13)
    (hf : rightCount A+rightCount B+rightCount C+rightCount D=13)
    (hAB : compatible A B=true)
    (hABC : compatible (A++B) C=true)
    (hABCD : compatible (A++B++C) D=true)
    (hx : containsCert (A++B++C++D)=false) :
    search=true := by
  have ha := of_decide_eq_true (List.mem_filter.mp hA).2
  have hb := of_decide_eq_true (List.mem_filter.mp hB).2
  have hc := of_decide_eq_true (List.mem_filter.mp hC).2
  have hd := of_decide_eq_true (List.mem_filter.mp hD).2
  change 1≤leftCount A ∧ 1≤rightCount A ∧ leftCount A≤4 ∧ rightCount A≤4 at ha
  change 1≤leftCount B ∧ 1≤rightCount B ∧ leftCount B≤4 ∧ rightCount B≤4 at hb
  change 1≤leftCount C ∧ 1≤rightCount C ∧ leftCount C≤4 ∧ rightCount C≤4 at hc
  change 1≤leftCount D ∧ 1≤rightCount D ∧ leftCount D≤4 ∧ rightCount D≤4 at hd
  unfold search
  simp only [survives]
  apply List.any_eq_true.mpr
  refine ⟨A,hA,?_⟩
  simp only [Bool.and_eq_true,List.nil_append]
  refine ⟨⟨⟨by apply decide_eq_true; omega,rfl⟩,rfl⟩,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨B,hB,?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨by apply decide_eq_true; omega,rfl⟩,hAB⟩,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨C,hC,?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨by apply decide_eq_true; omega,rfl⟩,hABC⟩,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨D,hD,?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨by apply decide_eq_true; omega,by apply decide_eq_true; omega⟩,hABCD⟩,?_⟩
  refine ⟨by apply decide_eq_true; omega,?_⟩
  have hh : containsCert (A++(B++(C++D)))=false := by simpa only [List.append_assoc] using hx
  simp only [List.append_assoc,hh,Bool.not_false]

#print axioms compatible_of_realizes
#print axioms count_append
#print axioms search_complete
end Erdos650Twelve.BalancedRank
