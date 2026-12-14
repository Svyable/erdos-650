import CutProfiles

/-! Closed arithmetic inventory. Only the profile membership test is decided here. -/
set_option autoImplicit false
namespace FirstFailure
abbrev Key := ℕ × ℕ × ℕ × ℕ

instance (l m r a : ℕ) : Decidable (Fits l m r a) := by unfold Fits; infer_instance

def block (l : ℕ) : List Key :=
  (List.range (16-l)).flatMap fun m =>
  (List.range (16-l-m)).flatMap fun r =>
  ([0,1].filter fun a => decide (Fits l m r a)).map fun a => (l,m,r,a)

def inventory : List Key := (List.range 16).flatMap block

theorem membership {l m r a : ℕ} (h : Fits l m r a) : (l,m,r,a) ∈ inventory := by
  have u := h
  unfold Fits at u
  dsimp only at u
  refine List.mem_flatMap.mpr ⟨l,List.mem_range.mpr (by omega),?_⟩
  unfold block
  refine List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨?_,decide_eq_true h⟩,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil]
  omega

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private theorem b0 : block 0 = [] := by decide +kernel
private theorem b1 : block 1 = [] := by decide +kernel
private theorem b2 : block 2 = [] := by decide +kernel
private theorem b3 : block 3 = [(3,4,3,0),(3,4,4,0),(3,5,3,0),(3,5,4,0),(3,5,5,0),(3,5,6,0),(3,6,3,0),(3,6,4,0),(3,6,5,0),(3,6,6,0),(3,7,3,0),(3,7,4,0),(3,7,5,0),(3,8,3,0),(3,8,4,0),(3,9,3,0)] := by decide +kernel
private theorem b4 : block 4 = [(4,3,4,0),(4,4,3,0),(4,4,3,1),(4,4,4,0),(4,4,4,1),(4,4,5,0),(4,4,6,0),(4,4,7,0),(4,5,3,0),(4,5,3,1),(4,5,4,0),(4,5,4,1),(4,5,5,0),(4,5,5,1),(4,5,6,0),(4,5,6,1),(4,6,3,0),(4,6,3,1),(4,6,4,0),(4,6,4,1),(4,6,5,0),(4,6,5,1),(4,7,3,0),(4,7,3,1),(4,7,4,0),(4,7,4,1),(4,8,3,0),(4,8,3,1)] := by decide +kernel
private theorem b5 : block 5 = [(5,3,5,0),(5,3,6,0),(5,4,4,0),(5,4,4,1),(5,4,5,0),(5,4,5,1),(5,4,6,0),(5,4,6,1),(5,5,4,0),(5,5,4,1),(5,5,5,0),(5,5,5,1),(5,6,4,0),(5,6,4,1)] := by decide +kernel
private theorem b6 : block 6 = [(6,3,5,0),(6,3,6,0),(6,4,5,0),(6,4,5,1)] := by decide +kernel
private theorem b7 : block 7 = [] := by decide +kernel
private theorem b8 : block 8 = [] := by decide +kernel
private theorem b9 : block 9 = [] := by decide +kernel
private theorem b10 : block 10 = [] := by decide +kernel
private theorem b11 : block 11 = [] := by decide +kernel
private theorem b12 : block 12 = [] := by decide +kernel
private theorem b13 : block 13 = [] := by decide +kernel
private theorem b14 : block 14 = [] := by decide +kernel
private theorem b15 : block 15 = [] := by decide +kernel

def keys : List Key := [
  (3,4,3,0),
  (3,4,4,0),
  (3,5,3,0),
  (3,5,4,0),
  (3,5,5,0),
  (3,5,6,0),
  (3,6,3,0),
  (3,6,4,0),
  (3,6,5,0),
  (3,6,6,0),
  (3,7,3,0),
  (3,7,4,0),
  (3,7,5,0),
  (3,8,3,0),
  (3,8,4,0),
  (3,9,3,0),
  (4,3,4,0),
  (4,4,3,0),
  (4,4,3,1),
  (4,4,4,0),
  (4,4,4,1),
  (4,4,5,0),
  (4,4,6,0),
  (4,4,7,0),
  (4,5,3,0),
  (4,5,3,1),
  (4,5,4,0),
  (4,5,4,1),
  (4,5,5,0),
  (4,5,5,1),
  (4,5,6,0),
  (4,5,6,1),
  (4,6,3,0),
  (4,6,3,1),
  (4,6,4,0),
  (4,6,4,1),
  (4,6,5,0),
  (4,6,5,1),
  (4,7,3,0),
  (4,7,3,1),
  (4,7,4,0),
  (4,7,4,1),
  (4,8,3,0),
  (4,8,3,1),
  (5,3,5,0),
  (5,3,6,0),
  (5,4,4,0),
  (5,4,4,1),
  (5,4,5,0),
  (5,4,5,1),
  (5,4,6,0),
  (5,4,6,1),
  (5,5,4,0),
  (5,5,4,1),
  (5,5,5,0),
  (5,5,5,1),
  (5,6,4,0),
  (5,6,4,1),
  (6,3,5,0),
  (6,3,6,0),
  (6,4,5,0),
  (6,4,5,1)]

theorem exact_keys : inventory = keys := by
  change block 0 ++ block 1 ++ block 2 ++ block 3 ++ block 4 ++ block 5 ++ block 6 ++ block 7 ++ block 8 ++ block 9 ++ block 10 ++ block 11 ++ block 12 ++ block 13 ++ block 14 ++ block 15 = keys
  rw [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15]
  rfl

theorem counts : keys.length = 62 ∧
    (keys.filter fun p => p.1 + p.2.1 + p.2.2.1 == 15).length = 22 := by decide +kernel

end FirstFailure
#print axioms FirstFailure.exact_keys
#print axioms FirstFailure.counts
