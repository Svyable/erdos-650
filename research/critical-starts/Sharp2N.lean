import CriticalStarts

namespace Erdos650.Critical

def six (d : Nat) := d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 23 ∨ d = 24

def scaled (t d : Nat) := ∃ a, six a ∧ d = t*a

private def labels : Fin 6 → Nat := fun i => [17,18,19,20,23,24][i.val]'(by simp)
private def values : Fin 6 → Nat := fun i => [81685,81702,81719,81700,81696,81720][i.val]'(by simp)

private theorem grid {a b : Nat} (ha : six a) (hd : a ∣ b)
    (lo : 81685 < b) (hi : b ≤ 81732) :
    b ∈ [81696,81700,81702,81719,81720] := by
  obtain ⟨k,rfl⟩ := hd
  simp only [List.mem_cons,List.not_mem_nil] 
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- A one-step loss at width 2N for every N = 24t. The only departing label
is 17t and the rank falls from six to five. -/
theorem sharp2N (t : Nat) (ht : 0 < t) :
    (∀ d, scaled t d → 1 ≤ d ∧ d ≤ 24*t) ∧
    Match (scaled t) 6 (2*(24*t)-1) (81685*t-1) ∧
    ¬ Match (scaled t) 6 (2*(24*t)-1) (81685*t) ∧
    (∀ d, scaled t d → d ∣ 81685*t → d = t*17) := by
  have mul : Function.Injective (fun n => t*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left ht e
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · have hi : ∀ i j, labels i = labels j → i = j := by decide
    have hj : ∀ i j, values i = values j → i = j := by decide
    have h : ∀ i, six (labels i) ∧ 81685 ≤ values i ∧ values i ≤ 81720 ∧ labels i ∣ values i := by
      unfold six
      decide
    refine ⟨fun i => t*labels i, fun i => t*values i, fun i j e => hi i j (mul e),
      fun i j e => hj i j (mul e), fun i => ⟨_,(h i).1,rfl⟩, ?_, ?_⟩
    · intro i
      dsimp only
      have := Nat.mul_le_mul_left t (h i).2.1
      have := Nat.mul_le_mul_left t (h i).2.2.1
      omega
    · intro i
      obtain ⟨k,hk⟩ := (h i).2.2.2
      exact ⟨k, by dsimp only; rw [hk,Nat.mul_assoc]⟩
  · rintro ⟨a,b,_,ib,ha,hb,hd⟩
    have hn : ((List.finRange 6).map b).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange 6).imp fun h e => h (ib e))
    have sub : (List.finRange 6).map b ⊆ [81696,81700,81702,81719,81720].map (fun n => t*n) := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨d,hd',he⟩ := ha i
      obtain ⟨k,hk⟩ := hd i
      rw [he,Nat.mul_assoc] at hk
      have h := hb i
      refine List.mem_map.mpr ⟨d*k,grid hd' ⟨k,rfl⟩ ?_ ?_,hk.symm⟩
      · apply Nat.lt_of_not_ge
        intro le
        have := Nat.mul_le_mul_left t le
        omega
      · apply Nat.le_of_not_lt
        intro lt
        have := Nat.mul_le_mul_left t (show 81733 ≤ d*k from lt)
        omega
    have := hn.length_le_of_subset sub
    simp at this
  · rintro _ ⟨a,ha,rfl⟩ ⟨k,e⟩
    rw [Nat.mul_comm 81685, Nat.mul_assoc] at e
    have he : 81685 = a*k := mul e
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Retain the other five pairs after losing the first one. -/
theorem five_after (t : Nat) (ht : 0 < t) :
    Match (scaled t) 5 (2*(24*t)-1) (81685*t) := by
  have mul : Function.Injective (fun n => t*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left ht e
  have hi : ∀ i j : Fin 5, labels i.succ = labels j.succ → i = j := by decide
  have hj : ∀ i j : Fin 5, values i.succ = values j.succ → i = j := by decide
  have h : ∀ i : Fin 5, six (labels i.succ) ∧ 81686 ≤ values i.succ ∧
      values i.succ ≤ 81720 ∧ labels i.succ ∣ values i.succ := by
    unfold six
    decide
  refine ⟨fun i => t*labels i.succ, fun i => t*values i.succ, fun i j e => hi i j (mul e),
    fun i j e => hj i j (mul e), fun i => ⟨_,(h i).1,rfl⟩, ?_, ?_⟩
  · intro i
    dsimp only
    have := Nat.mul_le_mul_left t (h i).2.1
    have := Nat.mul_le_mul_left t (h i).2.2.1
    omega
  · intro i
    obtain ⟨k,hk⟩ := (h i).2.2.2
    exact ⟨k, by dsimp only; rw [hk,Nat.mul_assoc]⟩

end Erdos650.Critical
