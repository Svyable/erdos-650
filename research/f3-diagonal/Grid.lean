import Profiles

namespace Erdos650PureThree.Profile

private def tot {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum
private theorem add {α : Type} (l : List α) (f g : α → Nat) :
    tot l (fun a => f a + g a) = tot l f + tot l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tot at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem zero {α : Type} (l : List α) : tot l (fun _ => 0) = 0 := by
  induction l <;> simp_all [tot]

private theorem swap {α β : Type} (l : List α) (r : List β) (f : α → β → Nat) :
    tot l (fun x => tot r (f x)) = tot r (fun y => tot l (fun x => f x y)) := by
  induction l with
  | nil => exact (zero r).symm
  | cons a l ih =>
    change tot r (f a) + tot l (fun x => tot r (f x)) =
      tot r (fun y => f a y + tot l (fun x => f x y))
    rw [ih,add]

private theorem mono {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih (by
      intro b hb; exact h b (by simp [hb])))

private theorem card {α : Type} (l : List α) (p : α → Bool) :
    tot l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tot at *
    cases h : p a <;> simp [h,ih,Nat.add_comm]

private theorem cover {α : Type} [DecidableEq α] {L : List α} (nd : L.Nodup)
    (R : List α) (sub : ∀ a ∈ L, a ∈ R) : L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have h := ih ht (R.erase a) (by
      intro p hp
      have ne : p ≠ a := fun e => ha (e ▸ hp)
      exact (List.mem_erase_of_ne ne).mpr (sub p (by simp [hp])))
    rw [List.length_erase_of_mem mem] at h
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

private theorem image {α β : Type} [DecidableEq β] {L : List α} (nd : L.Nodup)
    (f : α → β) (R : List β) (inj : ∀ a b, f a = f b → a = b)
    (sub : ∀ a ∈ L, f a ∈ R) : L.length ≤ R.length := by
  have n : (L.map f).Nodup :=
    List.pairwise_map.mpr (nd.imp (by intro a b ne e; exact ne (inj a b e)))
  have z := cover n R (by
    intro b h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact sub a ha)
  rwa [List.length_map] at z

private theorem restrict (L : List Int) (p : Int → Bool) (f : Int → Nat)
    (h : ∀ x ∈ L, p x = false → f x = 0) : tot L f = tot (L.filter p) f := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    have t := ih (by intro b hb; exact h b (by simp [hb]))
    unfold tot at *
    cases e : p a
    · simp [e,h a (by simp) e,t]
    · simp [e,t]

private theorem square (L : List Int) (p : Int → Bool) (f : Int → Int → Nat)
    (h : ∀ x ∈ L, ∀ y ∈ L, f x y ≠ 0 → p x = true ∧ p y = true) :
    tot L (fun x => tot L (f x)) =
    tot (L.filter p) (fun x => tot (L.filter p) (f x)) := by
  rw [restrict L p (fun x => tot L (f x)) (by
    intro x hx e
    apply Nat.eq_zero_of_le_zero
    rw [← zero L]
    apply mono
    intro y hy
    by_cases z : f x y = 0
    · exact Nat.le_of_eq z
    · have := (h x hx y hy z).1; simp_all)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply restrict
  intro y hy e
  by_cases z : f x y = 0
  · exact z
  · have := (h x (List.mem_filter.mp hx).1 y hy z).2; simp_all

private def W (E : List Cell) (t x y : Int) : Nat :=
  if x ≠ y ∧ (x,y+t) ∈ E ∧ (y,x+t) ∈ E then 1 else 0

private theorem directed (E : List Cell) (t : Int) (A : List Int) :
    tot A (fun x => tot A (W E t x)) = 2 * edges (W E) t A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change W E t a a + tot A (W E t a) +
      tot A (fun x => W E t x a + tot A (W E t x)) = 2 * (tot A (W E t a) + edges (W E) t A)
    have sym : (fun x => W E t x a) = W E t a := by
      funext x
      unfold W
      simp [ne_comm,and_comm]
    rw [add,sym,ih,show W E t a a = 0 by simp [W]]
    omega

private theorem constSum {α : Type} (l : List α) (n : Nat) :
    tot l (fun _ => n) = l.length * n := by
  induction l <;> simp_all [tot,Nat.succ_mul,Nat.add_comm]

private theorem group (E : List Cell) (T : List Int) (f : Cell → Int)
    (nd : T.Nodup) (sub : ∀ p ∈ E, f p ∈ T) :
    tot T (fun t => (E.filter fun p => f p == t).length) = E.length := by
  have h (p) (hp : p ∈ E) : tot T (fun t => if f p == t then 1 else 0) = 1 := by
    rw [card]
    have n := List.Pairwise.filter (fun t => f p == t) nd
    have eq : (T.filter fun t => f p == t).Perm [f p] := by
      apply (List.perm_ext_iff_of_nodup n (by simp)).mpr
      intro x
      simp [eq_comm]
      constructor
      · exact fun z => z.2
      · intro e; subst x; exact ⟨sub p hp,rfl⟩
    exact eq.length_eq
  have a := swap T E (fun t p => if f p == t then 1 else 0)
  simp only [card] at a
  rw [a]
  change tot E (fun p => (T.filter fun t => f p == t).length) = _
  have e : E.map (fun p => (T.filter fun t => f p == t).length) = E.map (fun _ => 1) := by
    apply List.map_congr_left
    intro p hp
    rw [← card]
    exact h p hp
  unfold tot
  rw [e]
  exact (constSum E 1).trans (Nat.mul_one _)

private def U (E : List Cell) (L : List Int) (s : Int) :=
  L.filter fun x => E.contains (x,s-x)

private def A (L R : List Int) (t : Int) :=
  L.filter fun x => R.contains (x+t)

private def V (E : List Cell) (s x y : Int) : Nat :=
  if x ≠ y ∧ (x,s-x) ∈ E ∧ (y,s-y) ∈ E then 1 else 0

private theorem off (l : List Int) (nd : l.Nodup) :
    tot l (fun x => tot l (fun y => if x ≠ y then 1 else 0)) = l.length * (l.length-1) := by
  rw [← constSum]
  unfold tot
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have e : (l.filter fun y => decide (x ≠ y)).Perm (l.erase x) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ nd) (nd.erase x)).mpr
    intro y
    by_cases h : y = x
    · subst y; simp [nd.not_mem_erase]
    · simp [List.mem_erase_of_ne h,Ne.symm h]
  have k := card l (fun y => decide (x ≠ y))
  simp only [decide_eq_true_eq,e.length_eq,List.length_erase_of_mem hx] at k
  exact k

private theorem sumSquare (E : List Cell) (L : List Int) (nd : L.Nodup) (s : Int) :
    tot L (fun x => tot L (V E s x)) = (U E L s).length * ((U E L s).length-1) := by
  rw [square L (fun x => E.contains (x,s-x)) (V E s) (by
    intro x _ y _ h; simp [V] at h; simp [h.2.1,h.2.2])]
  rw [← off _ (List.Pairwise.filter _ nd)]
  unfold tot U
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  simp at hx hy
  simp [V,hx.2,hy.2]

private theorem transport (E : List Cell) (L R S T : List Int) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T) (x : Int) (hx : x ∈ L) (y : Int) :
    tot S (fun s => V E s x y) ≤ tot T (fun t => W E t x y) := by
  let p := fun s => decide (x ≠ y ∧ (x,s-x) ∈ E ∧ (y,s-y) ∈ E)
  let q := fun t => decide (x ≠ y ∧ (x,y+t) ∈ E ∧ (y,x+t) ∈ E)
  have h := image (List.Pairwise.filter p sn) (fun s => s-y-x) (T.filter q)
    (by intro a b e; omega) (by
      intro s hs
      simp [p] at hs
      have m := allT x hx (s-y) (inside (y,s-y) hs.2.2.2).2
      simp [q,m,hs.2.1,show y+(s-y-x) = s-x by omega,
        show x+(s-y-x) = s-y by omega,hs.2.2.1,hs.2.2.2])
  rw [← card,← card] at h
  simpa [V,W,p,q] using h

private theorem twice (T : List Int) (f : Int → Nat) :
    tot T (fun t => 2*f t) = 2 * tot T f := by
  induction T <;> simp_all [tot,Nat.mul_add]

private theorem cross (E : List Cell) (L R S T : List Int) (ln : L.Nodup) (sn : S.Nodup)
    (inside : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R)
    (allT : ∀ x ∈ L, ∀ y ∈ R, y-x ∈ T) :
    twiceCollisions (S.map fun s => (U E L s).length) ≤
      2 * pairs (W E) (T.map fun t => (t,A L R t)) := by
  have eq (t) : tot L (fun x => tot L (W E t x)) = 2 * edges (W E) t (A L R t) := by
    rw [square L (fun x => R.contains (x+t)) (W E t) (by
      intro x _ y _ h
      simp [W] at h
      exact ⟨by simpa using (inside (y,x+t) h.2.2).2,
        by simpa using (inside (x,y+t) h.2.1).2⟩)]
    exact directed E t _
  unfold twiceCollisions pairs
  rw [List.map_map,List.map_map]
  change tot S (fun s => (U E L s).length * ((U E L s).length-1)) ≤
    2 * tot T (fun t => edges (W E) t (A L R t))
  rw [← twice]
  simp only [← sumSquare E L ln,← eq]
  rw [swap S L,swap T L]
  apply mono
  intro x hx
  rw [swap S L,swap T L]
  exact mono _ _ _ (fun y _ => transport E L R S T sn inside allT x hx y)

end Erdos650PureThree.Profile
