import FourSum

/-! Shape of the coupled law. Each of the two new coordinate values 38
occurs with only one partner. The grid itself has 100 values on each axis. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
namespace Erdos650Three.FourSum
open Finset Splice

theorem size : Fintype.card (Board A) = 363 := by
  simp [Board,A]

theorem x_count : (univ.image X).card = 101 := by decide +kernel
theorem y_count : (univ.image Y).card = 101 := by decide +kernel

theorem irreducible (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (univ.image X).card ≠ a*b := by
  rw [x_count]
  intro e
  have hp : Nat.Prime 101 := by decide
  have hd : a ∣ 101 := ⟨b,e⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · omega
  rw [h] at e
  omega

/-- A separated Cartesian factorization would multiply both projection
counts. Each factor has at most as many labels as distinct coordinate pairs. -/
theorem no_product (m n a b c d : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcard : m*n = Fintype.card (Board A))
    (ha : a ≤ m) (hb : b ≤ n) (hc : c ≤ m) (hd : d ≤ n)
    (hm' : m ≤ a*c) (hn' : n ≤ b*d)
    (hx : (univ.image X).card = a*b) (hy : (univ.image Y).card = c*d) : False := by
  rw [size] at hcard
  rw [x_count] at hx
  rw [y_count] at hy
  have h : ∀ i j : ℕ, 101 = i*j → (i=1 ∧ j=101) ∨ (i=101 ∧ j=1) := by
    intro i j e
    rcases (Nat.dvd_prime (by decide : Nat.Prime 101)).mp
      (show i ∣ 101 from ⟨j,e⟩) with rfl|rfl
    · rw [one_mul] at e
      omega
    · omega
  rcases h a b hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases h c d hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at hm'
    omega
  · have := Nat.mul_le_mul hc hb
    omega
  · have := Nat.mul_le_mul ha hd
    omega
  · norm_num at hn'
    omega

end Erdos650Three.FourSum
#print axioms Erdos650Three.FourSum.no_product
#print axioms Erdos650Three.FourSum.x_count
#print axioms Erdos650Three.FourSum.y_count
#print axioms Erdos650Three.FourSum.irreducible
