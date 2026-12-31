import CriticalStarts

namespace Erdos650.Critical

private theorem replace_one {r : Nat} {b : Fin r → Nat} (ib : Function.Injective b)
    (p : Fin r) {y : Nat} (free : ∀ i, b i ≠ y) :
    Function.Injective (fun i => if i = p then y else b i) := by
  intro i j h
  dsimp only at h
  split at h <;> split at h
  · exact ‹i = p›.trans ‹j = p›.symm
  · exact False.elim (free j h.symm)
  · exact False.elim (free i h)
  · exact ib h

private theorem off_grid {r d N : Nat}
    (a : Fin r → Nat) (ia : Function.Injective a) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ N)
    (big : N < d*r) : ∃ i, ¬ d ∣ a i := by
  apply Classical.byContradiction
  intro h
  have hn' : ((List.finRange r).map a).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange r).imp fun he eq => he (ia eq))
  have sub : (List.finRange r).map a ⊆ (List.range (r-1)).map (fun k => d*(k+1)) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    have div : d ∣ a i := Classical.byContradiction fun no => h ⟨i,no⟩
    obtain ⟨k,hk⟩ := div
    have := ha i
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      have lt : k+1 < r := by
        apply Nat.lt_of_not_ge
        intro ge
        have := Nat.mul_le_mul_left d ge
        omega
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),hk.symm⟩
  have := hn'.length_le_of_subset sub
  simp only [List.length_map,List.length_finRange,List.length_range] at this
  cases r <;> simp_all <;> omega

/-- If a shift loses rank and the departing row supplies r positions including
the left endpoint, every occupied point must be on that row. -/
private theorem locked {A : Nat → Prop} {r N x : Nat} {a b : Fin r → Nat}
    (ia : Function.Injective a) (ib : Function.Injective b) (ma : ∀ i, A (a i))
    (win : ∀ i, x < b i ∧ b i ≤ x+1+(2*N-1)) (dv : ∀ i, a i ∣ b i)
    (p : Fin r) (hp : b p = x+1) (hd : 0 < a p) (bound : a p*(r-1) < 2*N)
    (bad : ¬ Match A r (2*N-1) (x+1)) : ∀ i, a p ∣ b i := by
  let f := fun k : Fin r => x+1+a p*k.val
  have hf : Function.Injective f := by
    intro i j e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e))
  have hn : ((List.finRange r).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange r).imp fun h e => h (hf e))
  have dx : a p ∣ x+1 := hp ▸ dv p
  have sub : (List.finRange r).map f ⊆ (List.finRange r).map b := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    apply Classical.byContradiction
    intro no
    have free : ∀ i, b i ≠ f k := fun i e => no (List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩)
    have ne := free p
    have ub := Nat.mul_le_mul_left (a p) (show k.val ≤ r-1 by omega)
    unfold f at ne
    apply bad
    refine ⟨a,_,ia,replace_one ib p free,ma,?_,?_⟩
    · intro i
      split
      · unfold f; omega
      · have := win i
        have : b i ≠ b p := fun h => ‹i ≠ p› (ib h)
        omega
    · intro i
      split
      · subst i; exact Nat.dvd_add dx (Nat.dvd_mul_right _ _)
      · exact dv i
  intro i
  apply Classical.byContradiction
  intro no
  have miss : b i ∉ (List.finRange r).map f := by
    intro h
    obtain ⟨k,_,e⟩ := List.mem_map.mp h
    exact no (e ▸ (show a p ∣ f k from Nat.dvd_add dx (Nat.dvd_mul_right _ _)))
  have sub' : b i :: (List.finRange r).map f ⊆ (List.finRange r).map b := by
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · exact List.mem_map.mpr ⟨i,List.mem_finRange _,e.symm⟩
    · exact sub e
  have := (List.nodup_cons.mpr ⟨miss,hn⟩).length_le_of_subset sub'
  simp at this
  omega

/-- In the original problem even r-1 available multiples suffice to repair the shift. -/
theorem strict_loss {A : Nat → Prop} {r N x : Nat}
    (ha : ∀ d, A d → 1 ≤ d ∧ d ≤ N)
    (old : Match A r (2*N-1) x) (bad : ¬ Match A r (2*N-1) (x+1)) :
    ∃ d, A d ∧ d ∣ x+1 ∧ 2*N ≤ d*(r-1) ∧ ¬ d ∣ 2*N-1 := by
  obtain ⟨a,b,ia,ib,ma,win,dv⟩ := old
  by_cases lost : ∃ p, b p = x+1
  · obtain ⟨p,hp⟩ := lost
    have pos := (ha _ (ma p)).1
    have dx : a p ∣ x+1 := hp ▸ dv p
    have blocked (y : Nat) (lo : x+1 < y) (hi : y ≤ x+1+(2*N-1)) (dy : a p ∣ y)
        (free : ∀ i, b i ≠ y) : False := by
      apply bad
      refine ⟨a,_,ia,replace_one ib p free,ma,?_,?_⟩
      · intro i
        split
        · exact ⟨lo,hi⟩
        · have := win i
          have : b i ≠ b p := fun e => ‹i ≠ p› (ib e)
          omega
      · intro i
        split
        · subst i; exact dy
        · exact dv i
    have nn := (ha _ (ma p)).2
    refine ⟨_,ma p,dx,?_,?_⟩
    · apply Nat.le_of_not_lt
      intro bound
      have big : N < a p*r := by
        apply Nat.lt_of_not_ge
        intro le
        obtain ⟨k,hk⟩ := spare pos b p hp
        have := Nat.mul_pos pos (show 0 < k.val+1 by omega)
        have := Nat.mul_le_mul_left (a p) (show k.val+1 ≤ r from k.isLt)
        exact blocked (x+1+a p*(k.val+1)) (by omega) (by omega)
          (Nat.dvd_add dx (Nat.dvd_mul_right _ _)) hk
      obtain ⟨i,off⟩ := off_grid a ia (fun j => ha _ (ma j)) big
      have ne : p ≠ i := by intro e; subst i; exact off (Nat.dvd_refl _)
      have all := locked ia ib ma (fun j => by have := win j; omega) dv p hp pos bound bad
      have wi := win i
      have ai := ha _ (ma i)
      have alt : ∃ y, x < y ∧ y ≤ x+1+(2*N-1) ∧ a i ∣ y ∧ ¬ a p ∣ y := by
        by_cases up : b i + a i ≤ x+1+(2*N-1)
        · refine ⟨_,by omega,up,Nat.dvd_add (dv i) (Nat.dvd_refl _),?_⟩
          intro h
          exact off ((Nat.dvd_add_iff_right (all i)).mpr h)
        have low : x+1 < b i - a i := by
          apply Nat.lt_of_not_ge
          intro h
          have e : a i = b i - (x+1) := by omega
          exact off (e.symm ▸ Nat.dvd_sub (all i) dx)
        refine ⟨b i-a i,by omega,by omega,Nat.dvd_sub (dv i) (Nat.dvd_refl _),?_⟩
        intro h
        have e : b i - (b i - a i) = a i := by omega
        exact off (e ▸ Nat.dvd_sub (all i) h)
      obtain ⟨y,lo,hi,dy,ny⟩ := alt
      have free : ∀ j, b j ≠ y := fun j e => ny (e ▸ all j)
      let c := fun j => if j = i then y else b j
      have wc : ∀ j, x < c j ∧ c j ≤ x+1+(2*N-1) := by
        intro j; unfold c; split
        · exact ⟨lo,hi⟩
        · have := win j; omega
      have dc : ∀ j, a j ∣ c j := by
        intro j; unfold c; split
        · subst j; exact dy
        · exact dv j
      have cp : c p = x+1 := by simp [c,ne,hp]
      have h := locked ia (replace_one ib i free) ma wc dc p cp pos bound bad i
      exact ny (by simpa using h)
    · intro h
      apply blocked (x+1+(2*N-1)) (by omega) (Nat.le_refl _) (Nat.dvd_add dx h)
      intro i
      have := win i
      omega
  · apply False.elim
    apply bad
    refine ⟨a,b,ia,ib,ma,?_,dv⟩
    intro i
    have := win i
    have : b i ≠ x+1 := fun e => lost ⟨i,e⟩
    omega

end Erdos650.Critical
