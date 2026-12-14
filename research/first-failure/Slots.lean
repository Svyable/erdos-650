import Coverage
namespace FirstFailure

-- L and M list only strict interior marks in their respective bands.
structure Slots (p : Profile) where
  N : Int
  L : List Int
  M : List Int
  E : List (Int × Int)
  left : L.length = p.1-1
  mid : M.length = p.2.1-1
  size : E.length = p.1+p.2.1+p.2.2.1+1
  unique : E.Nodup
  bands : ∀ x y, (x,y) ∈ E → (x ∈ L ∨ x = N) ∧ (y ∈ M ∨ y = 2*N) ∧
    x ≤ N ∧ N < y ∧ y ≤ 2*N ∧ y-x ≤ N
  reflect : ∀ y, (N,y) ∈ E → 0 < 2*N-y → 2*N-y ∈ L

def box (L M : List Int) := L.flatMap fun x => M.map fun y => (x,y)

theorem box_length (L M : List Int) : (box L M).length = L.length*M.length := by
  induction L with
  | nil => simp [box]
  | cons x xs ih =>
    unfold box at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem slots_empty (p : Profile) (hp : p ∈ excluded) : Slots p → False := by
  rcases p with ⟨l,m,r,a,b,c⟩
  have ov := (List.mem_filter.mp hp).2
  simp only [overflow, decide_eq_true_eq] at ov
  intro w
  have bound (D : List Int) (hd : ∀ y, (w.N,y) ∈ w.E → y < 2*w.N → y ∈ D) :
      w.E.length ≤ w.L.length*w.M.length + D.length + 1 := by
    let cover := (w.N,2*w.N) :: (box w.L w.M ++ D.map (fun y => (w.N,y)))
    have sub : w.E ⊆ cover := by
      rintro ⟨x,y⟩ he
      obtain ⟨hx,hy,h₁,h₂,h₃,h₄⟩ := w.bands x y he
      apply List.mem_cons.mpr
      by_cases t : y = 2*w.N
      · have u : x = w.N := by omega
        exact .inl (by rw [u,t])
      right
      apply List.mem_append.mpr
      by_cases u : x = w.N
      · subst x
        exact .inr (List.mem_map.mpr ⟨y, hd y he (by omega), rfl⟩)
      exact .inl (List.mem_flatMap.mpr ⟨x, hx.resolve_right u,
        List.mem_map.mpr ⟨y,hy.resolve_right t,rfl⟩⟩)
    simpa only [cover,List.length_cons,List.length_append,box_length,List.length_map]
      using w.unique.length_le_of_subset sub
  have h := bound w.M (fun y he ht => (w.bands _ _ he).2.1.resolve_right (by omega))
  have k := bound (w.L.map (fun x => 2*w.N-x)) (by
    intro y he ht
    exact List.mem_map.mpr ⟨2*w.N-y, w.reflect y he (by omega), by omega⟩)
  rw [List.length_map] at k
  rw [w.size,w.left,w.mid] at h k
  dsimp only at h k
  omega
#print axioms slots_empty
end FirstFailure
