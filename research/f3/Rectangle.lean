import Lean

namespace Erdos650.Nine

theorem thirds_counts (l m r : Nat) (hs : l+m+r=8)
    (hlm : 6 ≤ l*m) (hmr : 6 ≤ m*r) (hlr : 6 ≤ l*r) :
    (l=2 ∧ m=3 ∧ r=3) ∨ (l=3 ∧ m=2 ∧ r=3) ∨
      (l=3 ∧ m=3 ∧ r=2) := by
  have hl : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 ∨ l=5 ∨ l=6 ∨ l=7 ∨ l=8 := by omega
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem four_not_three {a b c d x y z : Int}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : a=x ∨ a=y ∨ a=z) (hb : b=x ∨ b=y ∨ b=z)
    (hc : c=x ∨ c=y ∨ c=z) (hd : d=x ∨ d=y ∨ d=z) : False := by
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
    rcases hc with hc|hc|hc <;> rcases hd with hd|hd|hd <;> omega

theorem rectangle_2_3 {a b u v w x y z : Int}
    (hab : a < b) (huv : u < v) (hvw : v < w)
    (h : ∀ s t : Int, (s=a ∨ s=b) → (t=u ∨ t=v ∨ t=w) →
      2*t-s=x ∨ 2*t-s=y ∨ 2*t-s=z) : False := by
  exact four_not_three
    (show 2*u-b < 2*v-b by omega)
    (show 2*v-b < 2*w-b by omega)
    (show 2*w-b < 2*w-a by omega)
    (h b u (Or.inr rfl) (Or.inl rfl))
    (h b v (Or.inr rfl) (Or.inr (Or.inl rfl)))
    (h b w (Or.inr rfl) (Or.inr (Or.inr rfl)))
    (h a w (Or.inl rfl) (Or.inr (Or.inr rfl)))

theorem rectangle_3_2 {a b c u v x y z : Int}
    (hab : a < b) (hbc : b < c) (huv : u < v)
    (h : ∀ s t : Int, (s=a ∨ s=b ∨ s=c) → (t=u ∨ t=v) →
      2*t-s=x ∨ 2*t-s=y ∨ 2*t-s=z) : False := by
  exact four_not_three
    (show 2*u-c < 2*u-b by omega)
    (show 2*u-b < 2*u-a by omega)
    (show 2*u-a < 2*v-a by omega)
    (h c u (Or.inr (Or.inr rfl)) (Or.inl rfl))
    (h b u (Or.inr (Or.inl rfl)) (Or.inl rfl))
    (h a u (Or.inl rfl) (Or.inl rfl))
    (h a v (Or.inl rfl) (Or.inr rfl))

#print axioms thirds_counts
#print axioms four_not_three
#print axioms rectangle_2_3
#print axioms rectangle_3_2
end Erdos650.Nine
