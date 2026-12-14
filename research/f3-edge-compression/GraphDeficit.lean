import Shrink

/-! Local continuation replaces the label menus by directed edges. -/
set_option autoImplicit false
namespace ThreeEdge
variable {n : ℕ}

structure Graph (n : ℕ) where
  edge : Fin n → Fin n → Prop
  src : Fin (n+1) → Fin n
  dst : Fin (n+1) → Fin n
  used : ∀ i, edge (src i) (dst i)

structure Model (G : Graph n) (N : ℤ) (x : Fin n → ℤ) : Prop where
  pos : 0 < N
  inside : ∀ i, 0 < x i ∧ x i < 3*N
  injective : Function.Injective x
  step : ∀ i j, G.edge i j → x i < x j ∧ x j ≤ x i + N
  prev : ∀ i j, G.edge i j → x i + x i ≤ x j ∨
    ∃ k, G.edge k i ∧ x i + x i = x j + x k
  next : ∀ i j, G.edge i j → 3*N + x i ≤ x j + x j ∨
    ∃ k, G.edge j k ∧ x j + x j = x i + x k
  different : Function.Injective (fun i => x (G.dst i) - x (G.src i))

private def val (N : ℤ) (x : Fin n → ℤ) : Fin n ⊕ ℤ → ℤ
  | .inl i => x i
  | .inr k => k*N

private theorem move {N M : ℤ} {x y : Fin n → ℤ} {G : Graph n}
    (h : Model G N x) (mp : 0 < M) (mn : M < N)
    (err : ∀ i, -M < 4 * (N * y i - M * x i) ∧ 4 * (N * y i - M * x i) < M) :
    Model G M y := by
  let X := val N x
  let Y := val M y
  have close (i : Fin n ⊕ ℤ) :
      -M < 4 * (N * Y i - M * X i) ∧ 4 * (N * Y i - M * X i) < M := by
    cases i with
    | inl i => exact err i
    | inr k =>
      change -M < 4 * (N * (k*M) - M * (k*N)) ∧ 4 * (N * (k*M) - M * (k*N)) < M
      rw [show N * (k*M) = M * (k*N) by ring]
      omega
  have cmp (a b c d : Fin n ⊕ ℤ) :
      Y a + Y b ≤ Y c + Y d ↔ X a + X b ≤ X c + X d := by
    have ca := close a
    have cb := close b
    have cc := close c
    have cd := close d
    have np := h.pos
    constructor
    · intro l
      by_contra! r
      have p := mul_le_mul_of_nonneg_left l np.le
      have q := mul_le_mul_of_nonneg_left (show X c + X d + 1 ≤ X a + X b by omega) mp.le
      linarith only [p,q,ca,cb,cc,cd]
    · intro l
      by_contra! r
      have p := mul_le_mul_of_nonneg_left l mp.le
      have q := mul_le_mul_of_nonneg_left (show Y c + Y d + 1 ≤ Y a + Y b by omega) np.le
      linarith only [p,q,ca,cb,cc,cd,mn]
  have eq (a b c d : Fin n ⊕ ℤ) :
      Y a + Y b = Y c + Y d ↔ X a + X b = X c + X d := by
    rw [le_antisymm_iff, le_antisymm_iff, cmp, cmp]
  have le (i j : Fin n) : y i ≤ y j ↔ x i ≤ x j := by
    simpa [X,Y,val] using cmp (.inl i) (.inr 0) (.inl j) (.inr 0)
  refine ⟨mp,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have l := cmp (.inl i) (.inr 0) (.inr 0) (.inr 0)
    have r := cmp (.inr 3) (.inr 0) (.inl i) (.inr 0)
    simp [X,Y,val] at l r
    have := h.inside i
    omega
  · intro i j e
    exact h.injective (le_antisymm ((le i j).mp e.le) ((le j i).mp e.ge))
  · intro i j e
    have s := cmp (.inl j) (.inr 0) (.inl i) (.inr 1)
    simp [X,Y,val] at s
    exact ⟨lt_of_not_ge (fun u => (h.step i j e).1.not_ge ((le j i).mp u)), s.mpr (h.step i j e).2⟩
  · intro i j e
    rcases h.prev i j e with l|⟨k,f,t⟩
    · left
      have s := cmp (.inl i) (.inl i) (.inl j) (.inr 0)
      simp [X,Y,val] at s
      exact s.mpr l
    exact .inr ⟨k,f,(eq (.inl i) (.inl i) (.inl j) (.inl k)).mpr t⟩
  · intro i j e
    rcases h.next i j e with l|⟨k,f,t⟩
    · exact .inl ((cmp (.inr 3) (.inl i) (.inl j) (.inl j)).mpr l)
    exact .inr ⟨k,f,(eq (.inl j) (.inl j) (.inl i) (.inl k)).mpr t⟩
  · intro i j e
    apply h.different
    have t := eq (.inl (G.dst i)) (.inl (G.src j)) (.inl (G.dst j)) (.inl (G.src i))
    change y (G.dst i) - y (G.src i) = y (G.dst j) - y (G.src j) at e
    change x (G.dst i) - x (G.src i) = x (G.dst j) - x (G.src j)
    simp only [X,Y,val] at t
    omega

theorem small_model {N : ℤ} {x : Fin n → ℤ} {G : Graph n} (h : Model G N x) :
    ∃ M : ℤ, M ≤ 5 * (5 : ℤ)^n ∧ ∃ y, Model G M y := by
  classical
  let P (k : ℕ) := ∃ y, Model G (k : ℤ) y
  have ex : ∃ k, P k := ⟨N.toNat,x,by rw [Int.toNat_of_nonneg h.pos.le]; exact h⟩
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,?_,z,hz⟩
  by_contra! big
  obtain ⟨M,mp,mn,y,r⟩ := reduce z (Nat.find ex) (by simpa using big)
  have m := move hz mp mn r
  have p : P M.toNat := ⟨y,by rw [Int.toNat_of_nonneg mp.le]; exact m⟩
  have := Nat.find_min' ex p
  omega

def Coverage (limit : ℕ) : Prop :=
  ∀ n < limit, ∀ G : Graph n, ∀ M : ℤ, 0 < M → M ≤ 5 * (5 : ℤ)^n →
    ∀ y, ¬ Model G M y
end ThreeEdge
#print axioms ThreeEdge.small_model
