import Charge

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PacketRanks.Sixteen
open WindowBudget Finset
variable {k N a : ℤ} {D A : Marks}

lemma run_grid (h : Data k N D A) (ha : a ∈ D) (z : ℤ) (dz : a ∣ z)
    (lo : k < z) (m : ℕ) (hi : z + ((m:ℤ)-1)*a < k+3*N) :
    m ≤ (part a A).card := by
  have p := (h.bounds a ha).1
  rw [←card_range m]
  apply card_le_card_of_injOn (fun i : ℕ => z + (i:ℤ)*a)
  · intro i e
    have t : (i:ℤ) ≤ (m:ℤ)-1 := by have := mem_range.mp e; omega
    have u := mul_le_mul_of_nonneg_right t p.le
    have d := Int.dvd_add dz (Int.dvd_mul_left (i:ℤ) a)
    exact mem_filter.mpr ⟨h.covers _ ha _ d (by nlinarith) (by linarith),d⟩
  · intro i _ j _ eq
    have t : (i:ℤ) = (j:ℤ) := mul_right_cancel₀ p.ne' (add_left_cancel eq)
    exact_mod_cast t

theorem grid_cap (h : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (many : A.card ≤ D.card)
    (low : 3*a < N) : (part a A).card ≤ 9 := by
  have p := (h.bounds a ha).1
  have split : (part a A).card + (outside a A).card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun z => a ∣ z)
  obtain ⟨_,lo,hi,_,dv⟩ := across k a p
  have high : N < 6*a := by
    by_contra! bad
    have := run_grid h ha _ dv lo 17 (by norm_num; linarith)
    omega
  have cnt := joint_count h p low high
  have eq := pair_count (outside a A)
  by_contra! big
  by_cases sm : N < 4*a
  · have code : (codes N a).card ≤ 4 := by
      simp only [codes,sm,ite_true]
      split_ifs <;> decide
    have t : (outside a A).card ≤ 5 := by omega
    have b := Nat.mul_le_mul_left (outside a A).card t
    omega
  · have code : (codes N a).card ≤ 8 := by
      simp only [codes,sm,ite_false]
      decide
    have th := run_grid h ha _ dv lo 11 (by norm_num; linarith)
    have t : (outside a A).card ≤ 4 := by omega
    have b := Nat.mul_le_mul_left (outside a A).card t
    omega

theorem three_middle (h : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (many : A.card ≤ D.card) :
    (part a (bandM k N A)).card ≤ 3 := by
  by_contra! bad
  have pos := (h.bounds a ha).1
  have non : (part a (bandM k N A)).Nonempty := card_pos.mp (by omega)
  obtain ⟨⟨c,_⟩,d,_⟩ := h.cuts
  obtain ⟨l,r,_⟩ := budgets (h.window ha) c d non
  have count := band_count k N (part a A)
  have eqL : bandL k N (part a A) = part a (bandL k N A) := by
    ext z; simp [part,bandL,and_assoc,and_comm,and_left_comm]
  have eqM : bandM k N (part a A) = part a (bandM k N A) := by
    ext z; simp [part,bandM,and_assoc,and_comm,and_left_comm]
  have eqR : bandR k N (part a A) = part a (bandR k N A) := by
    ext z; simp [part,bandR,and_assoc,and_comm]
  rw [eqL,eqM,eqR] at count
  have low : 3*a < N := by
    by_contra! small
    let Y := part a (bandM k N A)
    let u := Y.min' non
    have um : u ∈ Y := min'_mem _ _
    have sub : Y ⊆ {u,u+a,u+2*a} := by
      intro z hz
      have uz : u ≤ z := min'_le _ _ hz
      have du := (mem_filter.mp um).2
      have dz := (mem_filter.mp hz).2
      have ul := (mem_filter.mp (mem_filter.mp um).1).2.1
      have zh := (mem_filter.mp (mem_filter.mp hz).1).2.2
      obtain ⟨q,e⟩ := Int.dvd_sub dz du
      have q0 : 0 ≤ q := by nlinarith
      have q3 : q < 3 := by nlinarith
      have : q=0 ∨ q=1 ∨ q=2 := by omega
      simp only [mem_insert,mem_singleton]
      rcases this with rfl|rfl|rfl <;> omega
    have z := card_le_card sub
    have b1 := card_insert_le u ({u+a,u+2*a} : Marks)
    have b2 := card_insert_le (u+a) ({u+2*a} : Marks)
    rw [card_singleton] at b2
    change 3 < Y.card at bad
    omega
  have := grid_cap h ha marks many low
  omega

theorem stride_floor (h : Data k N D A) (ha : a ∈ D)
    (marks : A.card ≤ 15) (many : A.card ≤ D.card) : 3*N ≤ 10*a := by
  by_contra! bad
  obtain ⟨p,_⟩ := h.bounds a ha
  obtain ⟨_,lo,hi,_,dv⟩ := across k a p
  have cap := grid_cap h ha marks many (by omega)
  have := run_grid h ha _ dv lo 10 (by norm_num; linarith)
  omega

end PacketRanks.Sixteen
#print axioms PacketRanks.Sixteen.stride_floor
#print axioms PacketRanks.Sixteen.run_grid
#print axioms PacketRanks.Sixteen.grid_cap
#print axioms PacketRanks.Sixteen.three_middle
