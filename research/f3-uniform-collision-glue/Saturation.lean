import CollisionBound

namespace Erdos650PureThree

/-- Charge the entire rectangle, including cells missing from the packet. -/
theorem ambient_energy {E : Finset Cell} {L R : Finset ℤ}
    (sub : E ⊆ L ×ˢ R) (inj : Set.InjOn diffKey (↑E : Set Cell)) :
    let H := (L ×ˢ R) \ E
    (collisions (L ×ˢ R) sumKey).card ≤ 2 * H.card + (collisions H diffKey).card := by
  let G := L ×ˢ R
  let H := G \ E
  let I := G.image diffKey
  have hG : ∀ p ∈ G, diffKey p ∈ I := fun p hp => Finset.mem_image_of_mem _ hp
  have hH : ∀ p ∈ H, diffKey p ∈ I := fun p hp => hG p (Finset.mem_sdiff.mp hp).1
  refine (cross_count (show G ⊆ L ×ˢ R from fun _ hp => hp)).trans ?_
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
  | succ k => simp only [Nat.succ_sub_one]; nlinarith

/-- All cells with a permitted sum consume capacity, including unselected
ones. The other cells still pay for every repeated sum outside T. -/
theorem saturated_sieve {E : Finset Cell} {L R : Finset ℤ}
    (sub : E ⊆ L ×ˢ R) (inj : Set.InjOn diffKey (↑E : Set Cell))
    (T : Finset ℤ) (t : ℕ) :
    let G := L ×ˢ R
    let H := G \ E
    let K := G.filter (fun p => sumKey p ∈ T)
    2*t*K.card + (collisions (G \ K) sumKey).card ≤
      2*H.card + (collisions H diffKey).card + T.card*(t*(t+1)) := by
  intro G H K
  have sums : ∀ p ∈ K, sumKey p ∈ T := fun _ hp => (Finset.mem_filter.mp hp).2
  have convex : 2*t*K.card ≤ (collisions K sumKey).card + T.card*(t*(t+1)) := by
    rw [fiber_total K sumKey T sums, collisions_total K sumKey T sums, Finset.mul_sum]
    have h := Finset.sum_le_sum (s := T) (fun d _ => convex_nat t (fiber K sumKey d).card)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have mono {U : Finset Cell} (h : U ⊆ G) : collisions U sumKey ⊆ collisions G sumKey := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp h₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h a,h b⟩,h₂⟩
  have dis : Disjoint (collisions K sumKey) (collisions (G \ K) sumKey) := by
    apply Finset.disjoint_left.mpr
    intro p a b
    have x := (Finset.mem_product.mp (Finset.mem_filter.mp a).1).1
    have y := (Finset.mem_product.mp (Finset.mem_filter.mp b).1).1
    exact (Finset.mem_sdiff.mp y).2 x
  have bd := Finset.card_le_card (Finset.union_subset
    (mono (show K ⊆ G from Finset.filter_subset _ _))
    (mono (show G \ K ⊆ G from Finset.sdiff_subset)))
  rw [Finset.card_union_of_disjoint dis] at bd
  have cap : (collisions G sumKey).card ≤ 2*H.card + (collisions H diffKey).card :=
    ambient_energy sub inj
  omega

#print axioms ambient_energy
#print axioms saturated_sieve
end Erdos650PureThree
