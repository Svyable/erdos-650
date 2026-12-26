import F3Book.Fiber456SharpSearch

namespace F3Book.Sharp456

/-- A second-group check, used to checkpoint one expensive first-group subtree. -/
def secondCheck (i j : ℕ) : Bool :=
  decide (14 ≤ (group i).length+(group j).length*4) &&
  decide (cells (groups [i,j])).Nodup &&
  good (groups [i,j]) &&
  search 3 (j+1) [i,j] ((group i).length+(group j).length)

theorem root_of_seconds (i : ℕ) (hsize : (group i).length<14)
    (h : ∀ j∈List.range' (i+1) (209-(i+1)), secondCheck i j = false) :
    rootCheck i = false := by
  have hs : search 4 (i+1) [i] (group i).length = false := by
    unfold search
    rw [if_neg (not_le_of_gt hsize)]
    change (List.range' (i+1) (209-(i+1))).any (secondCheck i) = false
    apply List.any_eq_false.mpr
    intro j hj
    rw [h j hj]
    decide
  simp [rootCheck,hs]

#print axioms root_of_seconds
end F3Book.Sharp456
