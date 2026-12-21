import CollisionBound
import Mathlib.Data.Finset.Max

set_option autoImplicit false
namespace Erdos650PureThree

/-- A repeated midpoint forces a whole restricted sumset of missing differences.
Pair the smallest left endpoint with all others, then the largest with all
interior ones. Their difference ranges separate at s - a - b. -/
theorem midpoint_support {E : Finset Cell} {L R : Finset ℤ}
    (sub : E ⊆ L ×ˢ R) (inj : Set.InjOn diffKey (↑E : Set Cell)) (s : ℤ) :
    2 * (fiber E sumKey s).card ≤ (((L ×ˢ R) \ E).image diffKey).card + 3 := by
  let F := fiber E sumKey s
  let A := F.image Prod.fst
  let D := ((L ×ˢ R) \ E).image diffKey
  have size : A.card = F.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have u := (Finset.mem_filter.mp hp).2
    have v := (Finset.mem_filter.mp hq).2
    unfold sumKey at u v
    exact Prod.ext he (by omega)
  have row (x : ℤ) (hx : x ∈ A) : (x, s - x) ∈ E := by
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp hp
    change u + v = s at hv
    change (u, s - u) ∈ E
    rwa [show s - u = v by omega]
  have forced (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
      s - x - y ∈ D := by
    have px := Finset.mem_product.mp (sub (row x hx))
    have py := Finset.mem_product.mp (sub (row y hy))
    by_cases h : (x, s - y) ∈ E
    · have hn : (y, s - x) ∉ E := by
        intro h'
        have e : (x, s - y) = (y, s - x) :=
          inj h h' (show s - y - x = s - x - y by omega)
        exact ne (congrArg Prod.fst e)
      exact Finset.mem_image.mpr ⟨(y, s - x),
        Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨py.1, px.2⟩, hn⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(x, s - y),
        Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨px.1, py.2⟩, h⟩,
        show s - y - x = s - x - y by omega⟩
  change 2 * F.card ≤ D.card + 3
  rw [← size]
  by_cases h : A.Nonempty
  · let a := A.min' h
    let b := A.max' h
    have ha : a ∈ A := A.min'_mem h
    have hb : b ∈ A := A.max'_mem h
    let B := A.erase a
    let C := B.erase b
    let f := fun x y : ℤ => s - x - y
    have fi (x : ℤ) : Function.Injective (f x) := by
      intro u v he
      unfold f at he
      omega
    have inc : B.image (f a) ∪ C.image (f b) ⊆ D := by
      intro z hz
      rcases Finset.mem_union.mp hz with hl | hr
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
        exact forced a x ha (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨ne,hx'⟩ := Finset.mem_erase.mp hx
        exact forced b x hb (Finset.mem_erase.mp hx').2 ne.symm
    have sep : Disjoint (B.image (f a)) (C.image (f b)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hw
      obtain ⟨ne,hy'⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hy).2
      have lo : a ≤ y := A.min'_le y hy'
      have hi : x ≤ b := A.le_max' x (Finset.mem_erase.mp hx).2
      unfold f at eq
      omega
    have count := Finset.card_le_card inc
    rw [Finset.card_union_of_disjoint sep, Finset.card_image_of_injective _ (fi a),
      Finset.card_image_of_injective _ (fi b)] at count
    have first : B.card = A.card - 1 := Finset.card_erase_of_mem ha
    by_cases h' : b ∈ B
    · have second : C.card = B.card - 1 := Finset.card_erase_of_mem h'
      omega
    · have second : C = B := Finset.erase_eq_of_notMem h'
      rw [second] at count
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    omega

/-- In particular, holes confined to a single diagonal allow at most two
occupied cells per sum, regardless of how many holes the diagonal contains. -/
theorem support_sieve {E : Finset Cell} {L R T : Finset ℤ}
    (sub : E ⊆ L ×ˢ R) (inj : Set.InjOn diffKey (↑E : Set Cell))
    (sums : ∀ p ∈ E, sumKey p ∈ T) :
    E.card ≤ T.card * (((((L ×ˢ R) \ E).image diffKey).card + 3) / 2) := by
  let k := ((((L ×ˢ R) \ E).image diffKey).card + 3) / 2
  have bound (s : ℤ) (_ : s ∈ T) : (fiber E sumKey s).card ≤ k := by
    have h := midpoint_support sub inj s
    unfold k
    omega
  rw [fiber_total E sumKey T sums]
  have total := Finset.sum_le_sum (s := T) bound
  rw [Finset.sum_const, nsmul_eq_mul] at total
  exact total

/-- A full antidiagonal in a k by k square attains both bounds for every k ≥ 2.
The two extreme differences occur only at its endpoints. -/
theorem support_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ (L : Finset ℤ) (E : Finset Cell), L.card = k ∧ E ⊆ L ×ˢ L ∧
      Set.InjOn diffKey (↑E : Set Cell) ∧ E.card = k ∧
      (∀ p ∈ E, sumKey p = (k : ℤ) - 1) ∧
      (((L ×ˢ L) \ E).image diffKey).card = 2 * k - 3 := by
  let L := (Finset.range k).image (fun i : ℕ => (i : ℤ))
  let a := (k : ℤ) - 1
  let f := fun x : ℤ => (x, a - x)
  let E := L.image f
  have size : L.card = k := by
    unfold L
    have castInj : Function.Injective (fun i : ℕ => (i : ℤ)) := by
      intro i j hij
      change (i : ℤ) = (j : ℤ) at hij
      omega
    rw [Finset.card_image_of_injective _ castInj, Finset.card_range]
  have inside (x : ℤ) : x ∈ L ↔ 0 ≤ x ∧ x ≤ a := by
    unfold L a
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_range.mp hi
      omega
    · intro hx
      exact Finset.mem_image.mpr ⟨x.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have sub : E ⊆ L ×ˢ L := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have := (inside x).mp hx
    exact Finset.mem_product.mpr ⟨hx, (inside (a-x)).mpr (by omega)⟩
  have inj : Set.InjOn diffKey (↑E : Set Cell) := by
    intro p hp q hq he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hq
    change a - x - x = a - y - y at he
    exact congrArg f (show x = y by omega)
  have count : E.card = k := by
    unfold E
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), size]
  have sums : ∀ p ∈ E, sumKey p = a := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    change x + (a - x) = a
    omega
  refine ⟨L, E, size, sub, inj, count, sums, ?_⟩
  have full : fiber E sumKey a = E := by
    ext p
    exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, sums p h⟩⟩
  have low := midpoint_support sub inj a
  rw [full, count] at low
  let g := fun i : ℕ => (i : ℤ) + 1 - a
  have inc : ((L ×ˢ L) \ E).image diffKey ⊆ (Finset.range (2*k-3)).image g := by
    intro d hd
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hp',hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp'
    have bx := (inside x).mp hx
    have by' := (inside y).mp hy
    have ne : a - x ≠ y := by
      intro eq
      exact hn (Finset.mem_image.mpr ⟨x,hx,Prod.ext rfl eq⟩)
    change y - x ∈ (Finset.range (2*k-3)).image g
    refine Finset.mem_image.mpr ⟨(y-x+a-1).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · have ha : a = (k : ℤ) - 1 := rfl
      omega
    · unfold g
      omega
  have high := (Finset.card_le_card inc).trans Finset.card_image_le
  rw [Finset.card_range] at high
  omega

#print axioms support_sharp
#print axioms midpoint_support
#print axioms support_sieve
end Erdos650PureThree
