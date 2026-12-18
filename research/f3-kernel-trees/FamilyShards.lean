import TreeDefs

set_option autoImplicit false
namespace KernelTree

/-- Reassemble independent checked family slices without changing their global indices. -/
theorem famOK_of_take_drop (A W F k len : Nat) (fams : List (List Nat))
    (hp : famOK A W F k (fams.take len) = true)
    (hs : famOK A W F (k + len) (fams.drop len) = true) :
    famOK A W F k fams = true := by
  induction len generalizing k fams with
  | zero =>
    simpa only [Nat.add_zero, List.drop_zero] using hs
  | succ n ih =>
    cases fams with
    | nil => rfl
    | cons cl cls =>
      simp only [List.take_succ_cons, famOK] at hp
      rw [List.drop_succ_cons, Nat.add_succ, ← Nat.succ_add] at hs
      exact Bool.and_eq_true_iff.mpr
        ⟨(Bool.and_eq_true_iff.mp hp).1, ih (k + 1) cls (Bool.and_eq_true_iff.mp hp).2 hs⟩

/-- Check split literal data directly, without computing large `take` or `drop` expressions. -/
theorem famOK_of_append (A W F k : Nat) (as bs : List (List Nat))
    (ha : famOK A W F k as = true)
    (hb : famOK A W F (k + as.length) bs = true) :
    famOK A W F k (as ++ bs) = true := by
  induction as generalizing k with
  | nil => simpa only [List.nil_append, List.length_nil, Nat.add_zero] using hb
  | cons cl cls ih =>
    simp only [List.cons_append, famOK] at ha ⊢
    rw [List.length_cons, Nat.add_succ, ← Nat.succ_add] at hb
    exact Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp ha).1, ih (k+1) (Bool.and_eq_true_iff.mp ha).2 hb⟩

/-- A separately checked count and reassembled family slices give the unchanged top-level check. -/
theorem famsOK_of_slices (A W F nf : Nat) (fams : List (List Nat))
    (hc : nf ≤ fams.length) (hf : famOK A W F 0 fams = true) :
    famsOK A W F nf fams = true := by
  simp [famsOK, hc, hf]

/-- A reset of the second slice's index can accept a malformed packed table. -/
theorem familyShard_offset_control :
    famOK 0 2 4 0 ([[], []].take 1) = true ∧
    famOK 0 2 4 0 ([[], []].drop 1) = true ∧
    famOK 0 2 4 1 ([[], []].drop 1) = false := by decide +kernel

#print axioms famOK_of_take_drop
#print axioms famOK_of_append
#print axioms famsOK_of_slices
#print axioms familyShard_offset_control
end KernelTree
