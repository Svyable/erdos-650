import Applications

namespace Erdos650PureThree

/-- The first h+1 powers of two, starting at one. -/
def powers : Nat → List Int
  | 0 => [1]
  | h+1 => 1 :: (powers h).map (fun x => 2*x)

private theorem power_spec (h : Nat) :
    (powers h).length = h+1 ∧ 1 ∈ powers h ∧
    (∀ x ∈ powers h, 1 ≤ x) ∧ (powers h).Pairwise (· < ·) ∧
    (∀ x ∈ powers h, ∀ y ∈ powers h, x < y → 2*x ≤ y) := by
  induction h with
  | zero => simp [powers]
  | succ h ih =>
    obtain ⟨sz,_,pos,inc,gap⟩ := ih
    rw [powers]
    refine ⟨by simp [sz],by simp,?_,List.pairwise_cons.mpr ⟨?_,?_⟩,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | t
      · omega
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp t
      have := pos a ha
      omega
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have := pos a ha
      omega
    · exact List.pairwise_map.mpr (inc.imp (by intro a b hab; omega))
    · intro x hx y hy lt
      rcases List.mem_cons.mp hx with rfl | t
      · omega
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp t
      have := pos a ha
      rcases List.mem_cons.mp hy with rfl | u
      · omega
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp u
      have := gap a ha b hb (by omega)
      omega

private theorem enumerate {α : Type} [DecidableEq α] (l : List α) :
    ∃ u : List α, u.Nodup ∧ ∀ a, a ∈ u ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨u,nd,spec⟩ := ih
    by_cases h : a ∈ u
    · refine ⟨u,nd,?_⟩
      intro b
      rw [List.mem_cons,← spec]
      exact ⟨Or.inr,fun t => t.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨a :: u,List.nodup_cons.mpr ⟨h,nd⟩,by simp [spec]⟩

set_option maxHeartbeats 1500000 in
/-- A genuine rectangle with exactly h holes attaining the universal bound.
Every off-diagonal cell and just (1,1) on the diagonal are occupied. -/
theorem sharp (h : Nat) :
    ∃ (E H : List Cell) (S : List Int),
      E.Nodup ∧ H.Nodup ∧ S.Nodup ∧ H.length = h ∧
      (∀ x y, (x,y) ∈ E ↔ x ∈ powers h ∧ y ∈ powers h ∧ (x ≠ y ∨ x = 1)) ∧
      (∀ x y, (x,y) ∈ H ↔ x ∈ powers h ∧ y ∈ powers h ∧ x = y ∧ x ≠ 1) ∧
      (∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q) ∧
      (∀ s, s ∈ S ↔ ∃ x y, (x,y) ∈ E ∧ x+y = s) ∧
      E.length = S.length + h*(h+1)/2 := by
  obtain ⟨sz,one,pos,inc,gap⟩ := power_spec h
  let A := powers h
  let cells := A.flatMap fun x => A.map fun y => (x,y)
  obtain ⟨E,nd,es⟩ := enumerate (cells.filter fun p : Cell => p.1 != p.2 || p.1 == 1)
  have mem (x y) : (x,y) ∈ E ↔ x ∈ A ∧ y ∈ A ∧ (x ≠ y ∨ x = 1) := by
    rw [es]
    simp [cells,and_assoc]
  let H := (A.erase 1).map fun x => (x,x)
  have an : A.Nodup := inc.imp (by intro x y lt eq; omega)
  have hn : H.Nodup := by
    apply List.pairwise_map.mpr
    exact (an.erase 1).imp (by intro a b ne e; exact ne (congrArg Prod.fst e))
  have hs : H.length = h := by
    unfold H A
    rw [List.length_map,List.length_erase_of_mem one,sz]
    omega
  have hm (x y) : (x,y) ∈ H ↔ x ∈ A ∧ y ∈ A ∧ x = y ∧ x ≠ 1 := by
    by_cases e : x = y
    · subst y
      by_cases t : x = 1
      · subst x
        simp [H,an.not_mem_erase]
      · simp [H,List.mem_erase_of_ne t,t]
    · simp [H,e,Ne.symm e]
  obtain ⟨S,sd,ss⟩ := enumerate (E.map fun p => p.1+p.2)
  have sums (s) : s ∈ S ↔ ∃ x y, (x,y) ∈ E ∧ x+y = s := by
    rw [ss,List.mem_map]
    exact ⟨fun ⟨p,a,b⟩ => ⟨p.1,p.2,a,b⟩,fun ⟨x,y,a,b⟩ => ⟨(x,y),a,b⟩⟩
  have g : Diagonal.Grid (· ∈ A) (· ∈ A) (fun x y => (x,y) ∈ E) 0 := by
    constructor
    · intro x y t
      obtain ⟨a,b,_⟩ := (mem x y).mp t
      exact ⟨a,b⟩
    · intro x y a b ne
      exact (mem x y).mpr ⟨a,b,.inl (by omega)⟩
    · intro x y u v p q eq
      obtain ⟨a,b,c⟩ := (mem x y).mp p
      obtain ⟨i,j,k⟩ := (mem u v).mp q
      have := pos x a
      have := pos y b
      have := pos u i
      have := pos v j
      have sep (r) (hr : r ∈ A) (s) (hs' : s ∈ A) : r ≥ s ∨ 2*r ≤ s := by
        by_cases lt : r < s
        · exact .inr (gap r hr s hs' lt)
        · exact .inl (by omega)
      have := sep x a u i
      have := sep u i x a
      have := sep y b v j
      have := sep v j y b
      have := sep x a y b
      have := sep y b x a
      have := sep u i v j
      have := sep v j u i
      omega
  have cnt := Diagonal.exact_count E A S g nd inc sd
    (by intro x; simp [Diagonal.aligned]) sums
  refine ⟨E,H,S,nd,hn,sd,hs,mem,hm,?_,sums,?_⟩
  · rintro ⟨x,y⟩ p ⟨u,v⟩ q eq
    change y-x = v-u at eq
    have t := g.unique p q eq
    exact Prod.ext t (by change y = v; omega)
  · unfold A at cnt
    rw [sz,Nat.add_sub_cancel,Nat.mul_comm (h+1) h] at cnt
    exact cnt

#print axioms sharp
end Erdos650PureThree
