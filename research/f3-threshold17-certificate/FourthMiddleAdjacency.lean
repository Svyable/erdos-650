import Mathlib.Tactic
import Mathlib.Data.Finset.Card
open Finset
namespace PacketRanks

/-- With four distinct middle marks and all intermediate congruent points present,
    the second and penultimate marks are consecutive multiples. -/
theorem fourth_middle_adjacency (M : Finset ℤ) {u t s v a : ℤ}
    (cap : M.card ≤ 4) (pa : 0 < a)
    (ht : t = u+a) (hsv : v = s+a) (ts : t < s)
    (mem : ∀ z, u ≤ z → z ≤ v → a ∣ z-u → z ∈ M)
    (dvd : a ∣ s-u) : s-t = a := by
  have hsu : a ∣ s-t := by
    have hd : a ∣ t-u := by
      rw [show t-u = a by omega]
    convert Int.dvd_sub dvd hd using 1; omega
  have le := Int.le_of_dvd (show 0 < s-t by omega) hsu
  by_contra ne
  have hq : a ∣ t+a-u := by
    convert Int.dvd_mul_right a 2 using 1; omega
  have hm : ({u,t,t+a,s,v} : Finset ℤ) ⊆ M := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with (hz|hz|hz|hz|hz) <;> rw [hz]
    · exact mem _ (by omega) (by omega) (by simp)
    · exact mem _ (by omega) (by omega) (by rw [show t-u = a by omega])
    · exact mem _ (by omega) (by omega) hq
    · exact mem _ (by omega) (by omega) dvd
    · apply mem _ (by omega) (by omega)
      rw [show v-u = (s-u) + a by omega]
      exact dvd_add dvd (dvd_refl a)
  have un : u ≠ t ∧ u ≠ t+a ∧ u ≠ s ∧ u ≠ v := by omega
  have tn : t ≠ t+a ∧ t ≠ s ∧ t ≠ v := by omega
  have qn : t+a ≠ s ∧ t+a ≠ v := by omega
  have sn : s ≠ v := by omega
  have hc : ({u,t,t+a,s,v} : Finset ℤ).card = 5 := by
    simp [card_insert_of_notMem, un.1,un.2.1,un.2.2.1,un.2.2.2,
      tn.1,tn.2.1,tn.2.2,qn.1,qn.2,sn]
  have := card_le_card hm
  omega
end PacketRanks
#print axioms PacketRanks.fourth_middle_adjacency
