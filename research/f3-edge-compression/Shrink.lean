import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small integer models for open 3N progression graphs. -/
set_option autoImplicit false
namespace ThreeEdge
open Finset

private theorem code {V : Type} (s : Finset V) (b : ℕ → V → ℕ)
    (hb : ∀ t i, b t i < 5) :
    ∃ c : ℕ → ℕ, (∀ t, c t < 5 ^ s.card) ∧
      ∀ t u, c t = c u → ∀ i ∈ s, b t i = b u i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨fun t => 5 * c t + b t a, ?_, ?_⟩
    · intro t
      change 5 * c t + b t a < 5 ^ (insert a s).card
      rw [card_insert_of_notMem ha, pow_succ]
      have := hb t a
      have := hc t
      omega
    · intro t u h i hi
      change 5 * c t + b t a = 5 * c u + b u a at h
      have := hb t a
      have := hb u a
      rcases mem_insert.mp hi with rfl | hi
      · omega
      exact he t u (by omega) i hi

/-- Remove a common positive scale increment. The coordinate error is
strictly below one fifth, measured before dividing by the old scale. -/
theorem reduce {V : Type} [Fintype V] (x : V → ℤ) (N : ℤ)
    (large : 5 * (5 : ℤ) ^ Fintype.card V < N) :
    ∃ M : ℤ, 0 < M ∧ M < N ∧ ∃ y : V → ℤ,
      ∀ i, -M < 4 * (N * y i - M * x i) ∧ 4 * (N * y i - M * x i) < M := by
  classical
  let B := 5 ^ Fintype.card V
  have castB : (B : ℤ) = (5 : ℤ) ^ Fintype.card V := by simp [B]
  rw [← castB] at large
  have nonneg : 0 ≤ (B : ℤ) := Int.natCast_nonneg _
  have pos : 0 < N := by omega
  let r (t : ℕ) (i : V) := ((t : ℤ) * x i) % N
  let b (t : ℕ) (i : V) := (5 * r t i / N).toNat
  have bounds (t : ℕ) (i : V) :
      (b t i : ℤ) * N ≤ 5 * r t i ∧ 5 * r t i < (b t i : ℤ) * N + N ∧ b t i < 5 := by
    have l : 0 ≤ r t i := Int.emod_nonneg _ pos.ne'
    have u : r t i < N := Int.emod_lt_of_pos _ pos
    have d : (b t i : ℤ) = 5 * r t i / N :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) pos.le)
    have a := Int.emod_add_mul_ediv (5 * r t i) N
    have m := Int.emod_nonneg (5 * r t i) pos.ne'
    have p := Int.emod_lt_of_pos (5 * r t i) pos
    have f : 5 * r t i / N < 5 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    rw [d, mul_comm]
    omega
  obtain ⟨c,hc,he⟩ := code univ b (fun t i => (bounds t i).2.2)
  have collision : ∃ u t : ℕ, u < t ∧ t ≤ B ∧ c u = c t := by
    by_contra! h
    let f : Fin (B+1) → Fin B := fun t => ⟨c t, by simpa [B] using hc t⟩
    have inj : Function.Injective f := by
      intro i j e
      have eq : c i = c j := congrArg Fin.val e
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with l|l|l
      · exact (h i j l (by omega) eq).elim
      · exact l
      exact (h j i l (by omega) eq.symm).elim
    have := Fintype.card_le_of_injective f inj
    simp at this
  obtain ⟨u,t,lt,le,eq⟩ := collision
  let M := N - ((t : ℤ) - u)
  refine ⟨M, by unfold M; omega, by unfold M; omega,
    fun i => x i - ((t : ℤ) * x i / N - (u : ℤ) * x i / N), ?_⟩
  intro i
  have h := bounds u i
  rw [he u t eq i (mem_univ _)] at h
  have g := bounds t i
  have err : N * (x i - ((t : ℤ) * x i / N - (u : ℤ) * x i / N)) - M * x i =
      r t i - r u i := by
    unfold r M
    rw [Int.emod_def, Int.emod_def]
    ring
  rw [err]
  unfold M
  omega

end ThreeEdge
#print axioms ThreeEdge.reduce
