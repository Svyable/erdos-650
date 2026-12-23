import Residue

namespace Erdos650PureThree.Profile

/-- First hit x, at least k and at most h hits in (0,W).
All hits used in the proof are required in the inventory. -/
def Run (M : List Int) (W k h d x : Int) : Prop :=
  0 < x ∧ x ≤ d ∧ x+(k-1)*d < W ∧ W ≤ x+h*d ∧
  ∀ i : Int, 0 ≤ i → i < k → x+i*d ∈ M

/-- The i-th hit (zero based) lies strictly between i W/h and (i+1) W/k. -/
theorem strip {M : List Int} {W k h d x i : Int} (row : Run M W k h d x)
    (kh : k ≤ h) (lo : 0 ≤ i) (hi : i < k) :
    i*W < h*(x+i*d) ∧ k*(x+i*d) < (i+1)*W := by
  obtain ⟨a,b,c,e,_⟩ := row
  constructor
  · have t := Int.mul_le_mul_of_nonneg_left e lo
    have u := Int.mul_lt_mul_of_pos_right (show i < h by omega) a
    rw [Int.mul_add,← Int.mul_assoc,Int.mul_comm i h,Int.mul_assoc] at t
    rw [Int.mul_add h]
    omega
  · have t := Int.mul_lt_mul_of_pos_left c (show 0 < i+1 by omega)
    have u := Int.mul_le_mul_of_nonneg_left b (show 0 ≤ k-(i+1) by omega)
    rw [Int.sub_mul,Int.sub_mul] at u
    rw [Int.mul_add (i+1),← Int.mul_assoc (i+1) (k-1),Int.mul_sub,
      Int.mul_one,Int.add_mul i 1 k,Int.one_mul,Int.mul_comm i k,
      Int.sub_mul,Int.add_mul (k*i),Int.mul_assoc k i] at t
    rw [Int.mul_add k]
    omega

def front (M : List Int) (W k j : Int) :=
  M.filter fun x => decide (k*x < j*W)

private def colour (W k r x : Int) : Nat :=
  if k*x < W then 0 else if k*x < (r+1)*W then 1 else 2

private theorem lower {W k h i j z : Int} (pos : 0 < W) (hp : 0 < h)
    (rel : h*j ≤ k*i) (kp : 0 < k) (lo : i*W < h*z) : j*W < k*z := by
  have a := Int.mul_le_mul_of_nonneg_right rel (show 0 ≤ W by omega)
  have b := Int.mul_lt_mul_of_pos_left lo kp
  rw [Int.mul_assoc,Int.mul_assoc] at a
  rw [← Int.mul_assoc k h,Int.mul_comm k h,Int.mul_assoc h k] at b
  exact Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt a b) (by omega)

/-- Choose the hits numbered 0,r,2r in every row. The two inequalities
make these three strips disjoint even if the hit counts differ. -/
theorem mixed_bands (D M : List Int) (W k h r : Int)
    (pos : 0 < W) (rp : 0 < r) (fits : r+r < k) (kh : k ≤ h)
    (first : h ≤ k*r) (second : h*(r+1) ≤ k*(r+r))
    (nd : D.Nodup) (inc : M.Pairwise (· < ·))
    (rows : ∀ d ∈ D, ∃ x, Run M W k h d x)
    (small : D.length ≤ 16) :
    D.length ≤ (front M W k (r+r+1)).length := by
  let A := D.map (fun d => r*d)
  have an : A.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (Int.eq_of_mul_eq_mul_left (by omega : r ≠ 0) eq)) nd
  have ap : ∀ a ∈ A, 0 < a := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    obtain ⟨x,u,v,_⟩ := rows d hd
    exact Int.mul_pos rp (by omega)
  have z := routed_grid A (front M W k (r+r+1)) (colour W k r) an ap
    (List.Pairwise.filter _ inc) (by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
      obtain ⟨x,row⟩ := rows d hd
      have start := (strip (i := 0) row kh (by omega) (by omega)).2
      simp only [Int.zero_mul,Int.add_zero,Int.zero_add,Int.one_mul] at start
      obtain ⟨l,m⟩ := strip (i := r) row kh (by omega) (by omega)
      obtain ⟨u,v⟩ := strip (i := r+r) row kh (by omega) fits
      have left := lower (j := 1) pos (by omega : 0 < h) (by simpa using first)
        (by omega : 0 < k) l
      rw [Int.one_mul] at left
      have right := lower pos (by omega : 0 < h) second (by omega : 0 < k) u
      have all := row.2.2.2.2
      have mx := all 0 (by omega) (by omega)
      simp only [Int.zero_mul,Int.add_zero] at mx
      refine ⟨(x,x+(r+r)*d),List.mem_filter.mpr ⟨mx,decide_eq_true (by dsimp; omega)⟩,
        List.mem_filter.mpr ⟨all _ (by omega) fits,decide_eq_true v⟩,?_,?_,
        ⟨x+r*d,List.mem_filter.mpr ⟨all _ (by omega) (by omega),decide_eq_true (by omega)⟩,
          ?_,?_⟩,.inl ?_⟩
      · simp [colour,start]
      · dsimp [colour]; (repeat' split) <;> omega
      · dsimp [colour]; (repeat' split) <;> omega
      · dsimp; rw [Int.add_mul]; omega
      · dsimp [step]; rw [Int.add_mul]; omega)
    (by simpa [A] using small)
  simpa [A] using z

private theorem add_band {M : List Int} {W k d x j : Int}
    (inc : M.Pairwise (· < ·)) (row : Run M W k k d x)
    (pos : 0 < W) (lo : 0 ≤ j) (hi : j < k) :
    (front M W k j).length + 1 ≤ (front M W k (j+1)).length := by
  obtain ⟨a,b⟩ := strip row (Int.le_refl _) lo hi
  have mem := row.2.2.2.2 j lo hi
  have nd : (front M W k j).Nodup :=
    List.Pairwise.filter _ (inc.imp (by intro u v lt e; omega))
  have full : ((x+j*d) :: front M W k j).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun h => by have := of_decide_eq_true (List.mem_filter.mp h).2; omega,nd⟩
  apply full.length_le_of_subset
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact List.mem_filter.mpr ⟨mem,decide_eq_true b⟩
  · obtain ⟨m,e⟩ := List.mem_filter.mp h
    have := of_decide_eq_true e
    exact List.mem_filter.mpr ⟨m,decide_eq_true (by rw [Int.add_mul,Int.one_mul]; omega)⟩

/-- An anchor attaining the lower hit count reserves all bands after
the chosen triple for arbitrary other labels. -/
theorem mixed_reserve (D M : List Int) (W k h r : Int) (s : Nat)
    (pos : 0 < W) (rp : 0 < r) (fits : r+r+1+s ≤ k) (kh : k ≤ h)
    (first : h ≤ k*r) (second : h*(r+1) ≤ k*(r+r))
    (nd : D.Nodup) (inc : M.Pairwise (· < ·))
    (rows : ∀ d ∈ D, ∃ x, Run M W k h d x)
    (anchor : ∃ d x, Run M W k k d x)
    (small : D.length ≤ 16) : D.length + s ≤ M.length := by
  obtain ⟨d,x,row⟩ := anchor
  have base := mixed_bands D M W k h r pos rp (by omega) kh first second nd inc rows small
  have walk (t : Nat) (ht : t ≤ s) : D.length + t ≤ (front M W k (r+r+1+t)).length := by
    induction t with
    | zero => simpa using base
    | succ t ih =>
      have next := add_band (j := r+r+1+t) inc row pos (by omega) (by omega)
      rw [show r+r+1+((t+1 : Nat) : Int) = r+r+1+t+1 by omega]
      have := ih (by omega)
      omega
  exact Nat.le_trans (walk s (Nat.le_refl _)) (List.length_filter_le _ _)

/-- Uniform k-hit families save k−3 marks with no restriction on the
parity of the labels, and no restriction on their common origin. -/
theorem uniform_hits (D M : List Int) (W : Int) (k : Nat)
    (pos : 0 < W) (many : 3 ≤ k) (nonempty : D ≠ [])
    (nd : D.Nodup) (inc : M.Pairwise (· < ·))
    (rows : ∀ d ∈ D, ∃ x, Run M W k k d x)
    (small : D.length ≤ 16) : D.length + (k-3) ≤ M.length := by
  apply mixed_reserve D M W k k 1 (k-3) pos (by decide) (by omega) (by omega)
    (by simp) (by omega) nd inc rows _ small
  cases D with
  | nil => contradiction
  | cons d ds => exact ⟨d,rows d (by simp)⟩

#print axioms strip
#print axioms mixed_bands
#print axioms mixed_reserve
#print axioms uniform_hits
end Erdos650PureThree.Profile
