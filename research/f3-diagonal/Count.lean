import Diagonal

namespace Erdos650PureThree.Diagonal

private def extras (d : Int) : List Int → List (Int × Int)
  | [] => []
  | x :: xs => xs.map (fun u => (x,u+d)) ++ extras d xs

private theorem extra_spec (d : Int) (A : List Int) (inc : A.Pairwise (· < ·)) :
    (extras d A).Nodup ∧
    (∀ x y, (x,y) ∈ extras d A ↔ x ∈ A ∧ y-d ∈ A ∧ x < y-d) := by
  induction A with
  | nil => simp [extras]
  | cons a as ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp inc
    obtain ⟨nd,spec⟩ := ih tail
    rw [extras]
    constructor
    · refine List.nodup_append.mpr ⟨?_,nd,?_⟩
      · apply List.pairwise_map.mpr
        apply tail.imp
        intro x y h he
        have : x+d = y+d := congrArg Prod.snd he
        omega
      · intro p hp q hq eq
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
        subst q
        have := lt a ((spec _ _).mp hq).1
        omega
    · intro x y
      rw [List.mem_append, spec, List.mem_cons, List.mem_cons]
      constructor
      · rintro (h | ⟨hx,hy,h⟩)
        · obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
          have e : a = x := congrArg Prod.fst eq
          have f : u+d = y := congrArg Prod.snd eq
          have := lt u hu
          exact ⟨.inl e.symm,.inr (by rwa [show y-d = u by omega]),by omega⟩
        · exact ⟨.inr hx,.inr hy,h⟩
      · rintro ⟨hx,hy,h⟩
        have lower : a ≤ x := by
          rcases hx with rfl|hx
          · omega
          · have := lt x hx; omega
        have mem := hy.resolve_left (by omega)
        rcases hx with rfl|hx
        · exact .inl (List.mem_map.mpr ⟨y-d,mem,Prod.ext rfl (by simp)⟩)
        · exact .inr ⟨hx,mem,h⟩

private theorem extra_count (d : Int) (A : List Int) :
    2 * (extras d A).length = A.length * (A.length - 1) := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    simp only [extras,List.length_append,List.length_map,List.length_cons,Nat.add_sub_cancel]
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons,Nat.add_sub_cancel] at ih ⊢
      rw [Nat.add_mul, Nat.mul_add (bs.length+1) bs.length 1] <;> omega

/-- E, A and S enumerate occupied cells, aligned rows and attained sums.
Only A needs to be in increasing order. Empty grids are included. -/
theorem exact_count {L R : Int → Prop} {d : Int}
    (E : List (Int × Int)) (A S : List Int)
    (g : Grid L R (fun x y => (x,y) ∈ E) d)
    (nd : E.Nodup) (inc : A.Pairwise (· < ·)) (sd : S.Nodup)
    (rows : ∀ x, x ∈ A ↔ aligned L R d x)
    (sums : ∀ s, s ∈ S ↔ ∃ x y, (x,y) ∈ E ∧ x+y = s) :
    E.length = S.length + A.length * (A.length - 1) / 2 := by
  let X := extras d A
  let K := E.filter (fun p => !(X.contains p))
  obtain ⟨xn,spec⟩ := extra_spec d A inc
  have ex (x y : Int) : (x,y) ∈ X ↔ aligned L R d x ∧ aligned L R d (y-d) ∧ x < y-d := by
    rw [← rows,← rows]
    exact spec x y
  have keep (p : Int × Int) : p ∈ K ↔ p ∈ E ∧ p ∉ X := by simp [K]
  have swap (x y : Int) (h : (x,y) ∈ X) : (x,y) ∈ E ∧ (y-d,x+d) ∈ K := by
    obtain ⟨a,b,t⟩ := (ex x y).mp h
    obtain ⟨m,n,_⟩ := (swap_iff g (y := y) (v := x+d) (show x ≠ y-d by omega)).mpr
      ⟨a,b,by omega,rfl⟩
    exact ⟨m,(keep _).mpr ⟨n,fun w => by have := ((ex _ _).mp w).2.2; omega⟩⟩
  have kn : K.Nodup := List.Pairwise.filter _ nd
  have split : E.Perm (K ++ X) := by
    have dis := List.nodup_append.mpr (show K.Nodup ∧ X.Nodup ∧
        ∀ a ∈ K, ∀ b ∈ X, a ≠ b from
      ⟨kn,xn,fun a ha b hb e => ((keep a).mp ha).2 (e.symm ▸ hb)⟩)
    apply (List.perm_ext_iff_of_nodup nd dis).mpr
    rintro ⟨x,y⟩
    rw [List.mem_append,keep]
    by_cases h : (x,y) ∈ X
    · exact ⟨fun _ => .inr h,fun _ => (swap x y h).1⟩
    · simp [h]
  let f := fun p : Int × Int => p.1+p.2
  have unique : (K.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ kn
    rintro ⟨x,y⟩ ⟨u,v⟩ a b ne eq
    change x+y = u+v at eq
    obtain ⟨m,i⟩ := (keep _).mp a
    obtain ⟨n,j⟩ := (keep _).mp b
    have diff : x ≠ u := fun h => ne (Prod.ext h (by change y = v; omega))
    obtain ⟨l,r,t,w⟩ := (swap_iff g diff).mp ⟨m,n,eq⟩
    by_cases h : x < u
    · exact i ((ex x y).mpr ⟨l,by rwa [show y-d = u by omega],by omega⟩)
    · exact j ((ex u v).mpr ⟨r,by rwa [show v-d = x by omega],by omega⟩)
  have perm : (K.map f).Perm S := by
    apply (List.perm_ext_iff_of_nodup unique sd).mpr
    intro s
    rw [sums,List.mem_map]
    constructor
    · rintro ⟨⟨x,y⟩,h,e⟩
      exact ⟨x,y,((keep _).mp h).1,e⟩
    · rintro ⟨x,y,h,e⟩
      by_cases hx : (x,y) ∈ X
      · exact ⟨(y-d,x+d),(swap x y hx).2,by change y-d+(x+d) = s; omega⟩
      · exact ⟨(x,y),(keep _).mpr ⟨h,hx⟩,e⟩
  have count : 2 * X.length = A.length * (A.length - 1) := extra_count d A
  have sz := perm.length_eq
  rw [List.length_map] at sz
  rw [split.length_eq,List.length_append,sz,← count]
  omega

#print axioms exact_count
end Erdos650PureThree.Diagonal

namespace Erdos650PureThree

abbrev Cell := Int × Int

def step (p : Cell) : Int := p.2 - p.1

/-- One ticket per hole and one per unordered pair on the same diagonal. -/
def holeBudget : List Cell → Nat
  | [] => 0
  | a :: t => 1 + (t.filter fun b => step a == step b).length + holeBudget t

theorem budget_le (H : List Cell) :
    2 * holeBudget H ≤ H.length * (H.length + 1) := by
  induction H with
  | nil => simp [holeBudget]
  | cons a t ih =>
    have h : (t.filter fun b => step a == step b).length ≤ t.length :=
      List.length_filter_le _ _
    rw [holeBudget, List.length_cons, Nat.add_mul, Nat.mul_add t.length (t.length+1) 1]
    omega

private def tickets (f : Cell → Cell → Cell) (g : Cell → Cell) : List Cell → List Cell
  | [] => []
  | a :: t => g a :: (((t.filter fun b => step a == step b).map (f a)) ++ tickets f g t)

private theorem ticket_count (f : Cell → Cell → Cell) (g : Cell → Cell) (H : List Cell) :
    (tickets f g H).length = holeBudget H := by
  induction H with
  | nil => rfl
  | cons a t ih =>
    simp only [tickets, List.length_cons, List.length_append, List.length_map, ih, holeBudget]
    omega

private theorem ticket_mem {f : Cell → Cell → Cell} {g : Cell → Cell}
    (symm : ∀ a b, f a b = f b a) (H : List Cell) :
    (∀ a ∈ H, g a ∈ tickets f g H) ∧
    (∀ a ∈ H, ∀ b ∈ H, a ≠ b → step a = step b → f a b ∈ tickets f g H) := by
  induction H with
  | nil => simp
  | cons c t ih =>
    have old {p} (hp : p ∈ tickets f g t) : p ∈ tickets f g (c :: t) :=
      List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr hp)))
    have newPair (b) (hb : b ∈ t) (he : step c = step b) :
        f c b ∈ tickets f g (c :: t) :=
      List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,beq_iff_eq.mpr he⟩,rfl⟩))))
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact List.mem_cons.mpr (.inl rfl)
      · exact old (ih.1 a h)
    · intro a ha b hb ne he
      rcases List.mem_cons.mp ha with rfl | h
      · exact newPair b ((List.mem_cons.mp hb).resolve_left (Ne.symm ne)) he
      rcases List.mem_cons.mp hb with rfl | k
      · rw [symm]
        exact newPair a h he.symm
      exact old (ih.2 a h b k ne he)

private theorem cover_length {E : List Cell} (nd : E.Nodup) (C : List Cell)
    (sub : ∀ p ∈ E, p ∈ C) : E.length ≤ C.length := by
  induction E generalizing C with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have h := ih ht (C.erase a) (by
      intro p hp
      have ne : p ≠ a := fun e => ha (e ▸ hp)
      exact (List.mem_erase_of_ne ne).mpr (sub p (by simp [hp])))
    rw [List.length_erase_of_mem mem] at h
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- Any list H covering the missing crossings works. S may overcount sums.
No shape, order or diagonal restriction on the holes is needed. -/
theorem arbitrary_holes (E H : List Cell) (S : List Int) (nd : E.Nodup)
    (unique : ∀ p ∈ E, ∀ q ∈ E, step p = step q → p = q)
    (cross : ∀ p ∈ E, ∀ q ∈ E, (p.1,q.2) ∈ E ∨ (p.1,q.2) ∈ H)
    (sums : ∀ p ∈ E, p.1 + p.2 ∈ S) :
    E.length ≤ S.length + holeBudget H ∧
    2 * E.length ≤ 2 * S.length + H.length * (H.length + 1) := by
  classical
  let rep := fun s : Int => Classical.epsilon (fun p : Cell => p ∈ E ∧ p.1 + p.2 = s)
  let owner := fun d : Int => Classical.epsilon (fun p : Cell => p ∈ E ∧ step p = d)
  have own (p : Cell) (hp : p ∈ E) : owner (step p) = p := by
    have h : owner (step p) ∈ E ∧ step (owner (step p)) = step p :=
      Classical.epsilon_spec (show ∃ z : Cell, z ∈ E ∧ step z = step p from ⟨p,hp,rfl⟩)
    exact unique _ h.1 _ hp h.2
  let pick := fun a b : Cell =>
    if (a.1,b.2) = rep (a.1+b.2) then (b.1,a.2) else (a.1,b.2)
  let f := fun a b : Cell => if a.1 ≤ b.1 then pick a b else pick b a
  -- Ties in row coordinate need a deterministic order even for unrelated steps.
  let F := fun a b : Cell => if a.1 = b.1 then (0,0) else f a b
  have symm (a b) : F a b = F b a := by
    unfold F f
    by_cases e : a.1 = b.1
    · simp [e]
    by_cases h : a.1 ≤ b.1
    · simp [e,Ne.symm e,h,show ¬ b.1 ≤ a.1 by omega]
    · simp [e,Ne.symm e,h,show b.1 ≤ a.1 by omega]
  let g := fun a => F a (owner (step a))
  obtain ⟨single,pair⟩ := ticket_mem (g := g) symm H
  have bound : E.length ≤ (S.map rep ++ tickets F g H).length := by
    apply cover_length nd
    intro p hp
    let q := rep (p.1+p.2)
    have hq : q ∈ E ∧ q.1 + q.2 = p.1+p.2 :=
      Classical.epsilon_spec (show ∃ z : Cell, z ∈ E ∧ z.1 + z.2 = p.1+p.2 from ⟨p,hp,rfl⟩)
    by_cases eq : p = q
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,sums p hp,eq.symm⟩))
    have ne : p.1 ≠ q.1 := fun e => eq (Prod.ext e (by omega))
    let a := (p.1,q.2)
    let b := (q.1,p.2)
    have he : step a = step b := by simp only [step,a,b]; omega
    have ab : a ≠ b := fun e => ne (show a.1 = b.1 from congrArg Prod.fst e)
    have pa : pick a b = p := by
      change (if p = q then q else p) = p
      simp [eq]
    have pb : pick b a = p := by
      have r : q = rep (q.1+q.2) := by rw [hq.2]
      change (if q = rep (q.1+q.2) then p else q) = p
      rw [ite_eq_left r]
    have fp : F a b = p := by
      have diff : a.1 ≠ b.1 := ne
      simp [F,diff,f,pa,pb]
    apply List.mem_append.mpr
    right
    rw [← fp]
    rcases cross p hp q hq.1 with i | i <;> rcases cross q hq.1 p hp with j | j
    · exact False.elim (ab (unique a i b j he))
    · have h := single b j
      unfold g at h
      rw [← he,own a i,symm] at h
      exact h
    · have h := single a i
      unfold g at h
      rw [he,own b j] at h
      exact h
    · exact pair a i b j ab he
  rw [List.length_append,List.length_map,ticket_count] at bound
  have := budget_le H
  exact ⟨bound,by omega⟩

#print axioms arbitrary_holes
end Erdos650PureThree
