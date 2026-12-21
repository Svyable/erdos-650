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
    cases h : p a <;> simp [List.filter_cons,h,ih,Nat.add_comm]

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
    List.pairwise_map.mpr (nd.imp (fun a b ne e => ne (inj a b e)))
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
    · simp [List.filter_cons,e,h a (by simp) e,t]
    · simp [List.filter_cons,e,t]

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
      simp [ne_comm,and_comm,and_left_comm,and_assoc]
    rw [add,sym,ih,show W E t a a = 0 by simp [W]]
    omega

end Erdos650PureThree.Profile
