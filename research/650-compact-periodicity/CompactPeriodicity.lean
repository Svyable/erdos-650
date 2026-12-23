/-!
# Erdős 650 compactification: infinitely many offsets, finitely many residues

For a finite label set `A`, an integer-offset matching window
`(n, n + W)` containing distinct multiples of distinct labels is periodic
in the offset `n` with any common multiple `L` of the labels.  Hence the
a priori infinite quantifier over all offsets collapses to the finitely
many residue classes `n % L`.

This is the compactness mechanism behind both the original width-`2N`
problem and the open width-`3N` variant: instantiate `W = 2 * N` or
`W = 3 * N`.  It does not by itself determine `f(m)` or `f₃(m)`; it turns
each fixed label set into a finite certificate.
-/

namespace Erdos650Compact

/-- Distinct labels in `A` hit distinct multiples in `(n, n + W)`. -/
def Hits (A : List Nat) (r W n : Nat) : Prop :=
  ∃ a b : Fin r → Nat,
    Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, n < b i ∧ b i < n + W) ∧
    (∀ i, a i ∣ b i)

/-- Shifting the window by a common multiple of all labels preserves hits. -/
theorem hits_add_period {A : List Nat} {r W n L : Nat}
    (hL : ∀ a ∈ A, a ∣ L) :
    Hits A r W (n + L) ↔ Hits A r W n := by
  constructor
  · rintro ⟨a, b, ha, hb, hA, hwin, hdvd⟩
    refine ⟨a, fun i => b i - L, ha, ?_, hA, ?_, ?_⟩
    · intro i j hij
      apply hb
      have hij' : b i - L = b j - L := hij
      have hi := (hwin i).1
      have hj := (hwin j).1
      omega
    · intro i
      have h1 := (hwin i).1
      have h2 := (hwin i).2
      show n < b i - L ∧ b i - L < n + W
      constructor <;> omega
    · intro i
      exact Nat.dvd_sub (hdvd i) (hL (a i) (hA i))
  · rintro ⟨a, b, ha, hb, hA, hwin, hdvd⟩
    refine ⟨a, fun i => b i + L, ha, ?_, hA, ?_, ?_⟩
    · intro i j hij
      apply hb
      have hij' : b i + L = b j + L := hij
      omega
    · intro i
      have h1 := (hwin i).1
      have h2 := (hwin i).2
      show n + L < b i + L ∧ b i + L < n + L + W
      constructor <;> omega
    · intro i
      exact Nat.dvd_add (hdvd i) (hL (a i) (hA i))

/-- Shifting by any number of periods preserves hits. -/
theorem hits_add_mul_period {A : List Nat} {r W n L : Nat}
    (hL : ∀ a ∈ A, a ∣ L) (k : Nat) :
    Hits A r W (n + k * L) ↔ Hits A r W n := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : n + (k + 1) * L = (n + k * L) + L := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hstep, hits_add_period hL, ih]

/-- Every offset is equivalent to its residue modulo a common period. -/
theorem hits_iff_mod {A : List Nat} {r W n L : Nat} (_hLpos : 0 < L)
    (hL : ∀ a ∈ A, a ∣ L) :
    Hits A r W n ↔ Hits A r W (n % L) := by
  have hn : n = n % L + (n / L) * L := by
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div n L).symm
  have h := hits_add_mul_period (r := r) (W := W) (n := n % L) hL (n / L)
  rwa [← hn] at h

/-- **Compactification.**  Checking all offsets is checking `L` residues. -/
theorem forall_hits_iff_forall_lt {A : List Nat} {r W L : Nat} (hLpos : 0 < L)
    (hL : ∀ a ∈ A, a ∣ L) :
    (∀ n, Hits A r W n) ↔ ∀ n < L, Hits A r W n := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    exact (hits_iff_mod hLpos hL).2 (h (n % L) (Nat.mod_lt n hLpos))

/-- Original Erdős 650 width: `W = 2N` collapses to finitely many residues. -/
theorem forall_hits_two_mul_iff {A : List Nat} {r N L : Nat} (hLpos : 0 < L)
    (hL : ∀ a ∈ A, a ∣ L) :
    (∀ n, Hits A r (2 * N) n) ↔ ∀ n < L, Hits A r (2 * N) n :=
  forall_hits_iff_forall_lt hLpos hL

/-- Open-3N width: `W = 3N` collapses to finitely many residues. -/
theorem forall_hits_three_mul_iff {A : List Nat} {r N L : Nat} (hLpos : 0 < L)
    (hL : ∀ a ∈ A, a ∣ L) :
    (∀ n, Hits A r (3 * N) n) ↔ ∀ n < L, Hits A r (3 * N) n :=
  forall_hits_iff_forall_lt hLpos hL

/-- Positive control: label `2`, width `3`, offset `1` hits `2`. -/
theorem control_positive : Hits [2] 1 3 1 := by
  refine ⟨fun _ => 2, fun _ => 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _
    exact Fin.ext (by omega)
  · intro i j _
    exact Fin.ext (by omega)
  · intro i
    simp
  · intro i
    show 1 < 2 ∧ 2 < 1 + 3
    constructor <;> omega
  · intro i
    exact Nat.dvd_refl 2

/-- Falsifier: label `2`, width `2`, offset `0` has only candidate `1`. -/
theorem control_falsifier : ¬ Hits [2] 1 2 0 := by
  rintro ⟨a, b, -, -, hA, hwin, hdvd⟩
  have ha : a 0 = 2 := by
    have := hA 0
    simp at this
    exact this
  have hb : b 0 = 1 := by
    have h1 := (hwin 0).1
    have h2 := (hwin 0).2
    omega
  have hd := hdvd 0
  rw [ha, hb] at hd
  exact absurd hd (by decide)

/-- Boundary control: the same falsifier repeats at every even offset. -/
theorem control_boundary (k : Nat) : ¬ Hits [2] 1 2 (0 + k * 2) := by
  rw [hits_add_mul_period (by simp) k]
  exact control_falsifier

end Erdos650Compact
