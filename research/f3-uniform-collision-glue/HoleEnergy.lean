import CollisionBound

namespace Erdos650PureThree

/-- The two mixed orientations cost at most one each per hole. Only repeated
differences among the holes themselves can cost more. -/
theorem hole_energy {E : Finset Cell} {L R : Finset ℤ}
    (sub : E ⊆ L ×ˢ R) (inj : Set.InjOn diffKey (↑E : Set Cell)) :
    let H := (L ×ˢ R) \ E
    (collisions E sumKey).card ≤ 2 * H.card + (collisions H diffKey).card := by
  let G := L ×ˢ R
  let H := G \ E
  let I := G.image diffKey
  have hG : ∀ p ∈ G, diffKey p ∈ I := fun p hp => Finset.mem_image_of_mem _ hp
  have hH : ∀ p ∈ H, diffKey p ∈ I := fun p hp => hG p (Finset.mem_sdiff.mp hp).1
  refine (cross_count sub).trans ?_
  change (collisions G diffKey).card ≤ 2 * H.card + (collisions H diffKey).card
  rw [collisions_total G diffKey I hG, collisions_total H diffKey I hH,
    fiber_total H diffKey I hH, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  have part : fiber G diffKey d = fiber H diffKey d ∪ fiber E diffKey d := by
    ext p
    simp only [fiber, H, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    by_cases hp : p ∈ E
    · simp [hp, show p ∈ G from sub hp]
    · simp [hp]
  have bound : (fiber G diffKey d).card ≤ (fiber H diffKey d).card + 1 := by
    rw [part]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (selected_fiber_le_one inj d) _)
  apply (Nat.mul_le_mul bound (Nat.sub_le_iff_le_add.mpr bound)).trans
  generalize (fiber H diffKey d).card = n
  cases n with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; nlinarith

theorem hole_sieve {E : Finset Cell} {L R T : Finset ℤ}
    (sub : E ⊆ L ×ˢ R) (inj : Set.InjOn diffKey (↑E : Set Cell))
    (sums : ∀ p ∈ E, sumKey p ∈ T) (t : ℕ) :
    let H := (L ×ˢ R) \ E
    2*t*E.card ≤ 2*H.card + (collisions H diffKey).card + T.card*(t*(t+1)) := by
  have total := fiber_total E sumKey T sums
  have coll := collisions_total E sumKey T sums
  refine le_trans ?_ (Nat.add_le_add_right (hole_energy sub inj) (T.card*(t*(t+1))))
  rw [total, coll, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := T) (fun d _ => convex_nat t (fiber E sumKey d).card)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
  exact h

#print axioms hole_energy
#print axioms hole_sieve
end Erdos650PureThree
