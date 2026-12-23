import Grid

namespace Erdos650PureThree.Profile

private theorem split_size (c : Int → Nat) (M : List Int) :
    (M.filter fun x => c x == 0).length +
    (M.filter fun x => c x == 1).length +
    (M.filter fun x => c x == 2).length ≤ M.length := by
  induction M with
  | nil => simp
  | cons x xs ih =>
    by_cases a : c x = 0 <;> by_cases b : c x = 1 <;> by_cases d : c x = 2 <;>
      simp [a,b,d] <;> omega

/-- A row may choose its own triple and orientation. Its endpoints must
have colours zero and two, with centre colour one. -/
def Route (c : Int → Nat) (M : List Int) (d : Int) (e : Cell) : Prop :=
  e.1 ∈ M ∧ e.2 ∈ M ∧ c e.1 = 0 ∧ c e.2 = 2 ∧
  (∃ b ∈ M, c b = 1 ∧ e.1 + e.2 = 2*b) ∧
  (step e = 2*d ∨ step e = -(2*d))

theorem routed_grid (D M : List Int) (c : Int → Nat)
    (nd : D.Nodup) (pos : ∀ d ∈ D, 0 < d) (inc : M.Pairwise (· < ·))
    (rows : ∀ d ∈ D, ∃ e, Route c M d e)
    (small : D.length ≤ 16) : D.length ≤ M.length := by
  classical
  have choose (d : Int) : ∃ e, d ∈ D → Route c M d e := by
    by_cases h : d ∈ D
    · obtain ⟨e,r⟩ := rows d h
      exact ⟨e,fun _ => r⟩
    · exact ⟨(0,0),fun hd => (h hd).elim⟩
  let f := fun d => Classical.choose (choose d)
  have route (d : Int) (hd : d ∈ D) : Route c M d (f d) :=
    Classical.choose_spec (choose d) hd
  have inj (d e : Int) (hd : d ∈ D) (he : e ∈ D) (eq : step (f d) = step (f e)) :
      d = e := by
    have := (route d hd).2.2.2.2.2
    have := (route e he).2.2.2.2.2
    have := pos d hd
    have := pos e he
    omega
  have en : (D.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun a b ne eq => ne (inj _ _ a b (congrArg step eq))) nd
  let L := M.filter (fun x => c x == 0)
  let B := M.filter (fun x => c x == 1)
  let R := M.filter (fun x => c x == 2)
  have sn : (B.map (fun x => 2*x)).Nodup := by
    apply List.pairwise_map.mpr
    have bi : B.Pairwise (· < ·) := List.Pairwise.filter _ inc
    exact bi.imp (by intro a b h e; omega)
  have z := grid (D.map f) L R (B.map fun x => 2*x) en (List.Pairwise.filter _ inc) sn (by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,b,l,r,_⟩ := route d hd
    simp [L,R,a,b,l,r]) (by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,cb,eq⟩ := (route d hd).2.2.2.2.1
    exact List.mem_map.mpr ⟨b,by simp [B,hb,cb],eq.symm⟩) (by
    intro p hp q hq eq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact congrArg f (inj d e hd he eq)) (by rw [List.length_map]; exact small)
  rw [List.length_map,List.length_map] at z
  exact Nat.le_trans z (split_size c M)

private def parity (t x : Int) : Nat :=
  if (x-t)%2 = 0 then 1 else if (x-t)%4 = 1 then 0 else 2

private theorem odd_route {x t d : Int} {M : List Int} (odd : d%2 = 1)
    (a : x ∈ M) (b : x+d ∈ M) (e : x+2*d ∈ M) (center : (x+d-t)%2 = 0) :
    ∃ p, Route (parity t) M d p := by
  by_cases h : (x-t)%4 = 1
  · refine ⟨(x,x+2*d),a,e,?_,?_,⟨x+d,b,?_,?_⟩,.inl ?_⟩ <;>
      dsimp [parity,step] <;> (repeat' split) <;> omega
  · refine ⟨(x+2*d,x),e,a,?_,?_,⟨x+d,b,?_,?_⟩,.inr ?_⟩ <;>
      dsimp [parity,step] <;> (repeat' split) <;> omega

/-- Any four consecutive marks suffice for an odd step. Three suffice
when the middle mark has the prescribed common parity. -/
theorem odd_four (D M : List Int) (t : Int)
    (nd : D.Nodup) (inc : M.Pairwise (· < ·))
    (rows : ∀ d ∈ D, 0 < d ∧ d%2 = 1 ∧ ∃ x, x ∈ M ∧ x+d ∈ M ∧ x+2*d ∈ M ∧
      ((x+d-t)%2 = 0 ∨ x+3*d ∈ M))
    (small : D.length ≤ 16) : D.length ≤ M.length := by
  apply routed_grid D M (parity t) nd (fun d h => (rows d h).1) inc _ small
  intro d hd
  obtain ⟨_,odd,x,a,b,e,last⟩ := rows d hd
  by_cases h : (x+d-t)%2 = 0
  · exact odd_route odd a b e h
  · exact odd_route odd b (by rwa [show x+d+d = x+2*d by omega])
      (by rw [show x+d+2*d = x+3*d by omega]; exact last.resolve_left h) (by omega)

#print axioms routed_grid
#print axioms odd_four
private def thirds (t x : Int) : Nat :=
  if (x-t)%3 = 0 then 1 else if (x-t)%3 = 1 then 0 else 2

private theorem third_route {x t d : Int} {M : List Int} (unit : d%3 ≠ 0)
    (a : x ∈ M) (b : x+d ∈ M) (e : x+2*d ∈ M) (center : (x+d-t)%3 = 0) :
    ∃ p, Route (thirds t) M d p := by
  by_cases h : (x-t)%3 = 1
  · refine ⟨(x,x+2*d),a,e,?_,?_,⟨x+d,b,?_,?_⟩,.inl ?_⟩ <;>
      dsimp [thirds,step] <;> (repeat' split) <;> omega
  · refine ⟨(x+2*d,x),e,a,?_,?_,⟨x+d,b,?_,?_⟩,.inr ?_⟩ <;>
      dsimp [thirds,step] <;> (repeat' split) <;> omega

/-- Five consecutive hits suffice for all steps prime to three,
including mixed even and odd steps. A shorter row only needs to
contain a triple with its centre in the same residue class. -/
theorem third_five (D M : List Int) (t : Int)
    (nd : D.Nodup) (inc : M.Pairwise (· < ·))
    (rows : ∀ d ∈ D, 0 < d ∧ d%3 ≠ 0 ∧ ∃ x, x ∈ M ∧ x+d ∈ M ∧ x+2*d ∈ M ∧
      ((x+d-t)%3 = 0 ∨ (x+3*d ∈ M ∧ ((x+2*d-t)%3 = 0 ∨ x+4*d ∈ M))))
    (small : D.length ≤ 16) : D.length ≤ M.length := by
  apply routed_grid D M (thirds t) nd (fun d h => (rows d h).1) inc _ small
  intro d hd
  obtain ⟨_,unit,x,a,b,e,last⟩ := rows d hd
  by_cases h : (x+d-t)%3 = 0
  · exact third_route unit a b e h
  obtain ⟨u,v⟩ := last.resolve_left h
  by_cases k : (x+2*d-t)%3 = 0
  · exact third_route unit b (by rwa [show x+d+d = x+2*d by omega])
      (by rwa [show x+d+2*d = x+3*d by omega]) (by omega)
  · exact third_route unit e (by rwa [show x+2*d+d = x+3*d by omega])
      (by rw [show x+2*d+2*d = x+4*d by omega]; exact v.resolve_left k)  (by
        have u1 : d%3 = 1 ∨ d%3 = 2 := by omega
        have u2 : (x+d-t)%3 = 1 ∨ (x+d-t)%3 = 2 := by omega
        rcases u1 with i|i <;> rcases u2 with j|j <;> omega)

#print axioms third_five
end Erdos650PureThree.Profile
