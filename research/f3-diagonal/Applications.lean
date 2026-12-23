import Count

namespace Erdos650PureThree

set_option maxHeartbeats 2000000 in
private theorem four_budget (a b c d : Cell)
    (h : 8 ≤ holeBudget [a,b,c,d]) :
    step a = step b ∧ step a = step c ∧ step a = step d := by
  by_cases ab : step a = step b <;> by_cases ac : step a = step c <;>
    by_cases ad : step a = step d <;> by_cases bc : step b = step c <;>
    by_cases bd : step b = step d <;> by_cases cd : step c = step d <;>
    first | omega | (simp_all [holeBudget,List.filter_cons] <;> omega)

/-- L is the sorted four-row pool. The four missing cells may lie anywhere.
Only row coverage and the four-hole cover of the rectangle are used. -/
theorem four_by_five (L R : List Int) (E : List Cell) (S : List Int)
    (a b c d : Cell) (inc : L.Pairwise (· < ·)) (sz : L.length = 4)
    (nd : E.Nodup) (n : E.length = 16) (sd : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (cover : ∀ x ∈ L, ∀ y ∈ R, (x,y) ∈ E ∨ (x,y) ∈ [a,b,c,d])
    (unique : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (sums : ∀ s, s ∈ S ↔ ∃ x y, (x,y) ∈ E ∧ x+y = s) :
    9 ≤ S.length := by
  have h := (arbitrary_holes E [a,b,c,d] S nd unique
    (fun p hp q hq => cover _ (inside p hp).1 _ (inside q hq).2)
    (fun p hp => (sums _).mpr ⟨p.1,p.2,hp,rfl⟩)).1
  by_cases small : S.length ≤ 8
  · obtain ⟨ab,ac,ad⟩ := four_budget a b c d (by omega)
    have g : Diagonal.Grid (· ∈ L) (· ∈ R) (fun x y => (x,y) ∈ E) (step a) := by
      refine ⟨fun hp => inside _ hp, ?_, ?_⟩
      · intro x y hx hy ne
        rcases cover x hx y hy with t | t
        · exact t
        apply False.elim
        apply ne
        change step (x,y) = step a
        simp only [List.mem_cons,List.not_mem_nil,or_false] at t
        rcases t with t|t|t|t <;> rw [t] <;> omega
      · intro x y u v hp hq he
        have eq := unique (x,y) hp (u,v) hq he
        exact congrArg Prod.fst eq
    let A := L.filter (fun x => R.contains (x + step a))
    have ha : A.length ≤ L.length := List.length_filter_le _ _
    have cnt := Diagonal.exact_count E A S g nd (List.Pairwise.filter _ inc) sd
      (by intro x; simp [A,Diagonal.aligned]) sums
    have lim : A.length * (A.length - 1) ≤ 4 * 3 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · omega

#print axioms four_by_five
end Erdos650PureThree
