import Bands

namespace Erdos650PureThree.Profile

/-- The minus one excludes the right endpoint, even at exact divisibility. -/
def windowCount (X N d : Int) := (X+3*N-1)/d - X/d

theorem run_of_count {X N d k h : Int} {A M : List Int} (covering : Covers X N A M)
    (hd : d ∈ A) (pos : 0 < d) (lo : k ≤ windowCount X N d)
    (hi : windowCount X N d ≤ h) : ∃ x, Run M (3*N) k h d x := by
  let x := (X/d+1)*d-X
  have lower := Int.emod_add_mul_ediv X d
  have upper := Int.emod_add_mul_ediv (X+3*N-1) d
  rw [Int.mul_comm d] at lower upper
  have := Int.emod_nonneg X (by omega : d ≠ 0)
  have := Int.emod_lt_of_pos X pos
  have := Int.emod_nonneg (X+3*N-1) (by omega : d ≠ 0)
  have := Int.emod_lt_of_pos (X+3*N-1) pos
  have left := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ d by omega)
  have right := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ d by omega)
  unfold windowCount at left right
  rw [Int.sub_mul] at left right
  have form : x = X/d*d+d-X := by unfold x; rw [Int.add_mul,Int.one_mul]
  have bound : x+(k-1)*d < 3*N := by rw [Int.sub_mul,Int.one_mul]; omega
  refine ⟨x,by omega,by omega,bound,by omega,?_⟩
  intro i ii ik
  have l := Int.mul_le_mul_of_nonneg_right ii (show 0 ≤ d by omega)
  rw [Int.zero_mul] at l
  have r := Int.mul_le_mul_of_nonneg_right (show i ≤ k-1 by omega) (show 0 ≤ d by omega)
  have eq : x+i*d = (X/d+1+i)*d-X := by rw [Int.add_mul (X/d+1)]; unfold x; omega
  rw [eq]
  exact covering d hd _ (by omega) (by omega)

/-- A subset of the labels can pay for the entire cover. The remaining
labels have no spacing, residue or hit-count restrictions. -/
theorem window_core (X N k h r : Int) (A D M : List Int)
    (pos : 0 < N) (rp : 0 < r) (fits : r+r < k) (kh : k ≤ h)
    (first : h ≤ k*r) (second : h*(r+1) ≤ k*(r+r))
    (nd : D.Nodup) (inc : M.Pairwise (· < ·)) (covering : Covers X N A M)
    (sub : D ⊆ A) (good : ∀ d ∈ D, 0 < d ∧ k ≤ windowCount X N d ∧ windowCount X N d ≤ h)
    (anchor : ∃ d ∈ D, windowCount X N d = k)
    (small : D.length ≤ 16) (extra : (A.length : Int) ≤ D.length+k-(r+r+1)) :
    A.length ≤ M.length := by
  have rows (d : Int) (hd : d ∈ D) : ∃ x, Run M (3*N) k h d x :=
    run_of_count covering (sub hd) (good d hd).1 (good d hd).2.1 (good d hd).2.2
  obtain ⟨d,hd,eq⟩ := anchor
  have a : ∃ x, Run M (3*N) k k d x :=
    run_of_count covering (sub hd) (good d hd).1 (by omega) (by omega)
  have := mixed_reserve D M (3*N) k h r (k-(r+r+1)).toNat (by omega) rp
    (by omega) kh first second nd inc rows ⟨d,a⟩ small
  omega

example : windowCount 36 8 8 = 3 := by decide
example : windowCount 0 8 8 = 2 := by decide
example : windowCount 0 8 6 = 3 := by decide

#print axioms run_of_count
#print axioms window_core
end Erdos650PureThree.Profile
