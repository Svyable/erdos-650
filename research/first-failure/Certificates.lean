import Coverage
import Aligned
namespace FirstFailure
-- Necessary conditions only, deliberately allowing arbitrary coordinates and
-- ignoring all right-cut and degree clauses. An exclusion here is stronger.
structure CutModel (p : Profile) where
  N : ℤ
  L : Finset ℤ
  M : Finset ℤ
  E : Finset (ℤ × ℤ)
  left : L.card = p.1
  mid : M.card = p.2.1
  size : E.card = p.1+p.2.1+p.2.2.1+1
  aligned : p.2.2.2.1 = 1 → N ∈ L ∧ 2*N ∈ M
  bands : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ M ∧ e.1 ≤ N ∧ N < e.2 ∧ e.2 ≤ 2*N ∧ e.2-e.1 ≤ N
  pred : ∀ e ∈ E, 0 < 2*e.1-e.2 → 2*e.1-e.2 ∈ L

theorem refute (p : Profile) (hp : p ∈ excluded) : IsEmpty (CutModel p) := by
  rcases p with ⟨l,m,r,a,b,c⟩
  have ov := (List.mem_filter.mp hp).2
  simp only [overflow, decide_eq_true_eq] at ov
  constructor
  intro w
  obtain ⟨hl,hm⟩ := w.aligned ov.1
  have h := aligned_capacity w.N w.L w.M w.E hl hm w.bands w.pred
  rw [w.left,w.mid,w.size] at h
  exact (Nat.not_lt_of_ge h) ov.2
#print axioms refute
end FirstFailure
