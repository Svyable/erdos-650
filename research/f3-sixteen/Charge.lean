import WindowBudget
import Mathlib.Tactic

/-! Recover a stride from two marks off a chosen grid.
The only uncharged strides are integral multiples and large half multiples. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace PacketRanks.Sixteen
open WindowBudget Finset
variable {k N a b : ℤ} {D A : Marks}

def decode (N a : ℤ) (e : ℤ × ℤ) : ℤ :=
  if N < gap e ∨ a ∣ gap e then gap e / 2 else gap e

def outside (a : ℤ) (A : Marks) := A.filter fun z => ¬ a ∣ z

def pairs (T : Marks) := (T ×ˢ T).filter fun e => e.1 < e.2

lemma pair_count (T : Marks) : 2*(pairs T).card + T.card = T.card*T.card := by
  let R := (T ×ˢ T).filter fun e => e.2 < e.1
  have eq : R = (pairs T).image Prod.swap := by
    ext ⟨x,y⟩
    simp [R,pairs,and_comm,and_left_comm,and_assoc]
  have size : R.card = (pairs T).card := by
    rw [eq,card_image_of_injective _ (by intro x y e; exact congrArg Prod.swap e)]
  have d : Disjoint (pairs T) R := by
    rw [disjoint_left]
    exact fun _ h g => (mem_filter.mp h).2.not_gt (mem_filter.mp g).2
  have u : pairs T ∪ R = T.offDiag := by
    ext ⟨x,y⟩
    simp only [pairs,R,mem_union,mem_filter,mem_product,mem_offDiag]
    grind
  have v := card_union_of_disjoint d
  rw [u,offDiag_card,size] at v
  have t : T.card ≤ T.card*T.card := by nlinarith
  omega

def exceptional (N a b : ℤ) := a ∣ b ∨ (a ∣ 2*b ∧ 3*N ≤ 4*b)

theorem charge (h : Data k N D A) (hb : b ∈ D)
    (ok : ¬ exceptional N a b) :
    b ∈ (pairs (outside a A)).image (decode N a) := by
  have no : ¬ a ∣ b := fun e => ok (.inl e)
  obtain ⟨p,q⟩ := h.bounds b hb
  let z := (edge k b).2
  have lo : k < z := (across k b p).2.1
  have hi : z ≤ k+b := (across k b p).2.2.1
  have dz : b ∣ z := (across k b p).2.2.2.2
  have top : z+2*b < k+3*N := by
    by_contra! bad
    have eq : b=N := by omega
    subst b
    apply h.active hb
    have eq' : z-N=k := by omega
    rw [←eq']; exact Int.dvd_sub dz (dvd_refl N)
  have m0 := h.covers _ hb z dz lo (by omega)
  have d1 := Int.dvd_add dz (dvd_refl b)
  have m1 := h.covers _ hb _ d1 (by omega) (by omega)
  have d2 := Int.dvd_add dz (Int.dvd_mul_left 2 b)
  have m2 := h.covers _ hb _ d2 (by omega) top
  have adjacent (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A)
      (u : ¬ a ∣ x) (v : ¬ a ∣ y) (e : y-x=b) :
      b ∈ (pairs (outside a A)).image (decode N a) := by
    refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,u⟩,mem_filter.mpr ⟨hy,v⟩⟩,by dsimp; omega⟩,?_⟩
    simp [decode,gap,e,no,not_lt.mpr q]
  have sep (x y : ℤ) (dx : a ∣ x) (e : y-x=b ∨ x-y=b) : ¬ a ∣ y := by
    intro dy
    apply no
    rcases e with e|e
    · rw [←e]; exact Int.dvd_sub dy dx
    · rw [←e]; exact Int.dvd_sub dx dy
  by_cases mid : a ∣ z+b
  · have u := sep (z+b) z mid (by omega)
    have v := sep (z+b) (z+2*b) mid (by omega)
    by_cases dbl : N < 2*b ∨ a ∣ 2*b
    · refine mem_image.mpr ⟨(z,z+2*b),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨m0,u⟩,mem_filter.mpr ⟨m2,v⟩⟩,by dsimp; omega⟩,?_⟩
      have eg : gap (z,z+2*b) = 2*b := by unfold gap; dsimp; omega
      simp only [decode,eg,dbl,ite_true]; omega
    push Not at dbl
    have m3 := h.covers _ hb _ (Int.dvd_add dz (Int.dvd_mul_left 3 b)) (by omega) (by omega)
    apply adjacent _ _ m2 m3 v _ (by omega)
    intro t
    have e := Int.dvd_sub t mid
    rw [show z+3*b-(z+b)=2*b by omega] at e
    exact dbl.2 e
  by_cases u : a ∣ z
  · by_cases v : a ∣ z+2*b
    · have e := Int.dvd_sub v u
      rw [show z+2*b-z=2*b by omega] at e
      have short : 4*b < 3*N := by
        by_contra! bad
        exact ok (.inr ⟨e,bad⟩)
      have m3 := h.covers _ hb _ (Int.dvd_add dz (Int.dvd_mul_left 3 b)) (by omega) (by omega)
      have u3 := sep _ (z+3*b) v (by omega)
      refine mem_image.mpr ⟨(z+b,z+3*b),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨m1,mid⟩,mem_filter.mpr ⟨m3,u3⟩⟩,by dsimp; omega⟩,?_⟩
      have eg : gap (z+b,z+3*b) = 2*b := by unfold gap; dsimp; omega
      simp only [decode,eg,e,or_true,ite_true]; omega
    exact adjacent _ _ m1 m2 mid v (by omega)
  exact adjacent _ _ m0 m1 u mid (by omega)

def codes (N a : ℤ) : Marks :=
  if N < 4*a then {2,4,6,if 3*N ≤ 10*a then 5 else 7}
  else {2,4,6,8,10,7,9,11}

theorem code_mem (p : 0 < a) (low : 3*a < N) (high : N < 6*a)
    (bp : 0 < b) (bn : b ≤ N) (bad : exceptional N a b) :
    ∃ r ∈ codes N a, 2*b = a*r := by
  have dv : a ∣ 2*b := bad.elim (fun t => dvd_mul_of_dvd_right t 2) And.left
  obtain ⟨r,e⟩ := dv
  have rp : 0 < r := by nlinarith
  have ru : r < 12 := by nlinarith
  have odd : (¬ 2 ∣ r) → 3*N ≤ 4*b := by
    intro ne
    rcases bad with ⟨s,hs⟩|h
    · apply False.elim
      apply ne
      refine ⟨s,mul_left_cancel₀ p.ne' ?_⟩
      rw [←e,hs]; ring
    exact h.2
  refine ⟨r,?_,e⟩
  unfold codes
  split_ifs with h g
  · have : r ≤ 6 := by nlinarith
    have : 2 ∣ r ∨ 5 ≤ r := by
      by_contra! u
      have := odd u.1
      nlinarith
    simp only [mem_insert,mem_singleton]; omega
  · have : r ≤ 7 := by nlinarith
    have : 2 ∣ r ∨ 6 ≤ r := by
      by_contra! u
      have := odd u.1
      nlinarith
    simp only [mem_insert,mem_singleton]; omega
  · have : 2 ∣ r ∨ 6 ≤ r := by
      by_contra! u
      have := odd u.1
      nlinarith
    simp only [mem_insert,mem_singleton]; omega

theorem joint_count (h : Data k N D A) (p : 0 < a) (low : 3*a < N) (high : N < 6*a) :
    D.card ≤ (pairs (outside a A)).card + (codes N a).card := by
  let f := fun r : ℤ => a*r/2
  have sub : D ⊆ (pairs (outside a A)).image (decode N a) ∪ (codes N a).image f := by
    intro b hb
    by_cases t : exceptional N a b
    · obtain ⟨r,hr,eq⟩ := code_mem p low high (h.bounds b hb).1 (h.bounds b hb).2 t
      exact mem_union_right _ (mem_image.mpr ⟨r,hr,by unfold f; omega⟩)
    exact mem_union_left _ (charge h hb t)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end PacketRanks.Sixteen
#print axioms PacketRanks.Sixteen.pair_count
#print axioms PacketRanks.Sixteen.charge
#print axioms PacketRanks.Sixteen.code_mem
#print axioms PacketRanks.Sixteen.joint_count
