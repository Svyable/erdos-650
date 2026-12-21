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
