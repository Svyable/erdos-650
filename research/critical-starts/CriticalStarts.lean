import Std

/-! Integer open windows for Erdős 650. L counts interior positions, so width = L + 1.
The predicate A specifies the allowed positive labels. No periodicity is assumed. -/
namespace Erdos650.Critical

def Match (A : Nat → Prop) (r L x : Nat) : Prop :=
  ∃ a b : Fin r → Nat, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, A (a i)) ∧ (∀ i, x < b i ∧ b i ≤ x + L) ∧ (∀ i, a i ∣ b i)

/-- Only a sparse label with no replacement at the entering endpoint can cause loss. -/
def Critical (A : Nat → Prop) (r L x : Nat) : Prop :=
  ∃ d, A d ∧ d ∣ x ∧ L < d * r ∧ ¬ d ∣ L

private theorem spare {r d x : Nat} (hd : 0 < d) (b : Fin r → Nat)
    (p : Fin r) (hp : b p = x) :
    ∃ k : Fin r, ∀ i, b i ≠ x + d * (k.val + 1) := by
  let f := fun k : Fin r => x + d * (k.val + 1)
  have hf : Function.Injective f := by
    intro i j h
    have e := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h : d * (i.val + 1) = d * (j.val + 1))
    omega
  have hn : ((List.finRange r).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange r).imp (fun h h' => h (hf h'))
  have hx : x ∉ (List.finRange r).map f := by
    intro h
    obtain ⟨k, _, he⟩ := List.mem_map.mp h
    have := Nat.mul_pos hd (show 0 < k.val + 1 by omega)
    unfold f at he
    omega
  have hc := List.nodup_cons.mpr ⟨hx, hn⟩
  apply Classical.byContradiction
  intro h
  have hs : (x :: (List.finRange r).map f) ⊆ (List.finRange r).map b := by
    intro z hz
    rcases List.mem_cons.mp hz with e | e
    · exact List.mem_map.mpr ⟨p, List.mem_finRange _, hp.trans e.symm⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp e
    apply Classical.byContradiction
    intro hm
    exact h ⟨k, fun i hi => hm (List.mem_map.mpr ⟨i, List.mem_finRange _, hi⟩)⟩
  have := hc.length_le_of_subset hs
  simp at this
  omega

theorem step {A : Nat → Prop} {r L x : Nat} (ha : ∀ d, A d → 0 < d)
    (h : Match A r L x) (safe : ¬ Critical A r L (x+1)) : Match A r L (x+1) := by
  obtain ⟨a,b,ia,ib,mem,win,dvd⟩ := h
  by_cases lost : ∃ p, b p = x+1
  · obtain ⟨p,hp⟩ := lost
    have dx : a p ∣ x+1 := hp ▸ dvd p
    have rep : ∃ y, x+1 < y ∧ y ≤ x+1+L ∧ a p ∣ y ∧ ∀ i, b i ≠ y := by
      by_cases dl : a p ∣ L
      · have := win p
        refine ⟨x+1+L, by omega, Nat.le_refl _, Nat.dvd_add dx dl, ?_⟩
        intro i
        have := win i
        omega
      have le : a p * r ≤ L := Nat.le_of_not_lt (fun lt => safe ⟨_, mem p, dx, lt, dl⟩)
      obtain ⟨k,hk⟩ := spare (ha _ (mem p)) b p hp
      have := Nat.mul_pos (ha _ (mem p)) (show 0 < k.val + 1 by omega)
      have ub := Nat.mul_le_mul_left (a p) (show k.val + 1 ≤ r from k.isLt)
      exact ⟨_, by omega, by omega, Nat.dvd_add dx (Nat.dvd_mul_right _ (k.val+1)), hk⟩
    obtain ⟨y,lo,hi,dy,free⟩ := rep
    refine ⟨a, fun i => if i = p then y else b i, ia, ?_, mem, ?_, ?_⟩
    · intro i j e
      dsimp only at e
      split at e <;> split at e
      · exact ‹i = p›.trans ‹j = p›.symm
      · exact False.elim (free j e.symm)
      · exact False.elim (free i e)
      · exact ib e
    · intro i
      dsimp only
      split
      · exact ⟨lo, hi⟩
      · have := win i
        have ne : b i ≠ b p := fun e => by apply ‹i ≠ p›; exact ib e
        omega
    · intro i
      dsimp only
      split
      · subst i; exact dy
      · exact dvd i
  · refine ⟨a,b,ia,ib,mem,?_,dvd⟩
    intro i
    have := win i
    have ne : b i ≠ x+1 := fun e => lost ⟨i,e⟩
    omega

theorem finite_iff (A : Nat → Prop) (r L P : Nat) (ha : ∀ d, A d → 0 < d) :
    (∀ x, 1 ≤ x → x ≤ P → Match A r L x) ↔
    ∀ x, 1 ≤ x → x ≤ P → (x = 1 ∨ Critical A r L x) → Match A r L x := by
  refine ⟨fun h x l u _ => h x l u, ?_⟩
  intro h x
  induction x with
  | zero => intro l; omega
  | succ x ih =>
    intro l u
    by_cases e : x+1 = 1 ∨ Critical A r L (x+1)
    · exact h _ l u e
    have := fun he => e (Or.inl he)
    exact step ha (ih (by omega) (by omega)) (fun hc => e (Or.inr hc))


/-- The density cutoff cannot drop by even one interior position in general windows.
At start d-1 use d, 2d, ..., rd. After one step every legal witness lies among
2d, ..., rd. Only d can trigger the loss. -/
theorem sharp (d r : Nat) (hd : 2 ≤ d) (hr : 0 < r) :
    let A := fun a => d ∣ a ∧ 0 < a ∧ a ≤ d*r
    Match A r (d*r-1) (d-1) ∧ ¬ Match A r (d*r-1) d ∧
      (∀ a, A a → a ∣ d → a = d) := by
  let f := fun i : Fin r => d * (i.val + 1)
  have pos (i : Fin r) : d ≤ f i := by
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one d).symm)
      (Nat.mul_le_mul_left d (by omega))
  have ub (i : Fin r) : f i ≤ d*r := Nat.mul_le_mul_left d i.isLt
  have inj : Function.Injective f := by
    intro i j h
    have := Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
      (show d * (i.val+1) = d * (j.val+1) from h)
    omega
  refine ⟨⟨f,f,inj,inj,?_,?_,fun i => Nat.dvd_refl _⟩,?_,?_⟩
  · intro i
    exact ⟨Nat.dvd_mul_right _ _, by have := pos i; omega, ub i⟩
  · intro i
    have := pos i
    have := ub i
    omega
  · rintro ⟨a,b,_,ib,mem,win,dvd⟩
    have hn : ((List.finRange r).map b).Nodup := by
      apply List.pairwise_map.mpr
      exact (List.nodup_finRange r).imp (fun h h' => h (ib h'))
    have ne : d ∉ (List.finRange r).map b := by
      intro h
      obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      have := win i
      omega
    have hs : (d :: (List.finRange r).map b) ⊆ (List.finRange r).map f := by
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · exact List.mem_map.mpr ⟨⟨0,hr⟩, List.mem_finRange _, (Nat.mul_one d).trans e.symm⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
      obtain ⟨k,hk⟩ := Nat.dvd_trans (mem i).1 (dvd i)
      have := win i
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        have lt : k < r := by
          apply Nat.lt_of_not_ge
          intro ge
          have h := Nat.mul_le_mul_left d ge
          rw [Nat.mul_succ] at hk
          omega
        exact List.mem_map.mpr ⟨⟨k,lt⟩, List.mem_finRange _, hk.symm⟩
    have := (List.nodup_cons.mpr ⟨ne,hn⟩).length_le_of_subset hs
    simp at this
    omega
  · intro a h ha
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) ha) (Nat.le_of_dvd h.2.1 h.1)


/-- Open width 22, N = 11. All 210 starts reduce to the first one.
The label 7 is sparse but divides 21. The labels 2, 3, 5 are dense. -/
theorem width22 (x : Nat) (hx : 1 ≤ x) :
    Match (fun a => a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7) 4 21 x := by
  let A := fun a : Nat => a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7
  have h : ∀ d, A d → 0 < d := by unfold A; omega
  apply (finite_iff A 4 21 x h).mpr _ x hx (Nat.le_refl _)
  intro y _ _ ev
  rcases ev with rfl | ⟨d,hd,_,lt,nd⟩
  · let a := fun i : Fin 4 => if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 2 then 5 else 7
    have inj : Function.Injective a := by
      intro i j eq
      unfold a at eq
      repeat' first | omega | split at eq
    refine ⟨a,a,inj,inj,?_,?_,fun _ => Nat.dvd_refl _⟩
    · intro i; unfold A a; repeat' first | omega | split
    · intro i; unfold a; repeat' first | omega | split
  · unfold A at hd
    have : d = 7 := by omega
    subst d
    exact False.elim (nd (by decide))

end Erdos650.Critical
