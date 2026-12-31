import ProvedAPI
import Strict
import Sharp2N

namespace Erdos650
open Critical

/-- All legal witnesses for one row of the integer window. -/
def row (L x d : ℕ) := (Finset.Ioc x (x+L)).filter (d ∣ ·)

/-- A choice of labels has a tight Hall obstruction.
The departing point was essential. The entering point misses this whole cut. -/
def Tight (A : Finset ℕ) (r L x : ℕ) : Prop :=
  ∃ a : Fin r → ℕ, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
    ∃ s : Finset (Fin r), (s.biUnion (fun i => row L x (a i))).card + 1 = s.card ∧
      (∃ i ∈ s, a i ∣ x) ∧ (∀ i ∈ s, ¬ a i ∣ x+L)

theorem loss_cut {A : Finset ℕ} {r L x : ℕ}
    (old : Match (· ∈ A) r L x) (bad : ¬ Match (· ∈ A) r L (x+1)) :
    Tight A r L (x+1) := by
  obtain ⟨a,b,ia,ib,ha,hb,hd⟩ := old
  let t := fun i => row L (x+1) (a i)
  have fail : ¬ ∀ s : Finset (Fin r), s.card ≤ (s.biUnion t).card := by
    intro h
    obtain ⟨c,hc,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
    exact bad ⟨a,c,ia,hc,ha,fun i => Finset.mem_Ioc.mp (Finset.mem_filter.mp (hm i)).1,
      fun i => (Finset.mem_filter.mp (hm i)).2⟩
  obtain ⟨s,hs⟩ := not_forall.mp fail
  let U := s.biUnion t
  have sub : s.image b ⊆ insert (x+1) U := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    by_cases e : b i = x+1
    · exact Finset.mem_insert.mpr (.inl e)
    have := hb i
    exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega),hd i⟩⟩))
  have out : x+1 ∉ U := by
    intro h
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp h
    exact (lt_irrefl _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ ib, Finset.card_insert_of_notMem out] at le
  change ¬ s.card ≤ U.card at hs
  have eq : U.card + 1 = s.card := by omega
  have same : s.image b = insert (x+1) U := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ ib, Finset.card_insert_of_notMem out, eq])
  have mem : x+1 ∈ s.image b := by rw [same]; exact Finset.mem_insert_self _ _
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp mem
  refine ⟨a,ia,ha,s,eq,⟨j,hj,he ▸ hd j⟩,?_⟩
  intro i hi hdiv
  have hL := hb j
  have hit : x+1+L ∈ U := Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega),hdiv⟩⟩
  have hm : x+1+L ∈ s.image b := by rw [same]; exact Finset.mem_insert_of_mem hit
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
  have := hb k
  omega

theorem integer_iff (A : Finset ℕ) (r N x : ℕ) :
    WindowMatching A r (2*N) x ↔ Match (· ∈ A) r (2*N-1) x := by
  have e (b : ℕ) : (b : ℝ) ∈ Set.Ioo (x : ℝ) (x + ((2*N : ℕ) : ℝ)) ↔
      x < b ∧ b ≤ x+(2*N-1) := by
    rw [Set.mem_Ioo, ← Nat.cast_add, Nat.cast_lt, Nat.cast_lt]
    omega
  simp only [WindowMatching, Match, e]

def Test (A : Finset ℕ) (r N x : ℕ) : Prop :=
  x = 1 ∨ ((∃ d ∈ A, d ∣ x ∧ 2*N ≤ d*(r-1) ∧ ¬ d ∣ 2*N-1) ∧ Tight A r (2*N-1) x)

theorem period_iff (A : Finset ℕ) (r N P : ℕ) (ha : A ⊆ Finset.Icc 1 N) :
    (∀ x : ℕ, x ∈ Finset.Icc 1 P → WindowMatching A r (2*N) x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 P → Test A r N x → WindowMatching A r (2*N) x := by
  simp only [integer_iff, Finset.mem_Icc]
  refine ⟨fun h x hx _ => h x hx, ?_⟩
  intro h x
  induction x with
  | zero => intro hx; omega
  | succ x ih =>
    intro hx
    by_cases z : x = 0
    · exact h _ hx (.inl (by omega))
    have prev := ih (by omega)
    by_contra bad
    exact bad (h _ hx (.inr ⟨strict_loss (fun _ h => Finset.mem_Icc.mp (ha h)) prev bad,loss_cut prev bad⟩))

theorem windowMatching_real_iff_critical (A : Finset ℕ) (r N : ℕ)
    (ha : A ⊆ Finset.Icc 1 N) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r (2*N) x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → Test A r N x → WindowMatching A r (2*N) x := by
  have hp : ∀ d ∈ A, 0 < d := fun _ h => (Finset.mem_Icc.mp (ha h)).1
  exact (windowMatching_real_iff_lcm A r (2*N) hp).trans (period_iff A r N _ ha)

theorem f_eq_sSup_critical (m : ℕ) :
    f m = sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m →
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → Test A r N x → WindowMatching A r (2*N) x} := by
  rw [f_eq_sSup_finite_starts]
  apply congrArg sSup
  ext r
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun N => forall_congr' fun A => forall_congr' fun ha =>
    forall_congr' fun _ => period_iff A r N _ ha

/-- Cheap arithmetic screen, without enumerating Hall cuts. -/
theorem windowMatching_real_iff_sparse (A : Finset ℕ) (r N : ℕ)
    (ha : A ⊆ Finset.Icc 1 N) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r (2 * N) x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) →
        (x = 1 ∨ ∃ d ∈ A, d ∣ x ∧ 2 * N ≤ d * (r - 1) ∧ ¬ d ∣ 2 * N - 1) →
          WindowMatching A r (2 * N) x := by
  constructor
  · intro h x hx _
    exact h x (by exact_mod_cast (Finset.mem_Icc.mp hx).1)
  · intro h
    apply (windowMatching_real_iff_critical A r N ha).mpr
    intro x hx test
    exact h x hx (Or.imp id (fun h => h.1) test)

/-- A single shift can destroy at most one pair. -/
theorem shift_one {A : Finset ℕ} {r N x : ℕ}
    (h : WindowMatching A (r+1) (2*N) x) :
    WindowMatching A r (2*N) ((x+1 : ℕ) : ℝ) := by
  obtain ⟨a,b,ia,ib,ha,win,dv⟩ := (integer_iff A (r+1) N x).mp h
  obtain ⟨p,hp⟩ : ∃ p : Fin (r+1), ∀ i, b i = x+1 → i = p := by
    by_cases e : ∃ i, b i = x+1
    · obtain ⟨p,hp⟩ := e
      exact ⟨p,fun i hi => ib (hi.trans hp.symm)⟩
    · exact ⟨0,fun i hi => (e ⟨i,hi⟩).elim⟩
  apply (integer_iff A r N (x+1)).mpr
  refine ⟨a ∘ p.succAbove,b ∘ p.succAbove,ia.comp (Fin.succAbove_right_injective (p := p)),
    ib.comp (Fin.succAbove_right_injective (p := p)),fun i => ha (p.succAbove i),?_,fun i => dv (p.succAbove i)⟩
  intro i
  have := win (p.succAbove i)
  have ne : b (p.succAbove i) ≠ x+1 := fun e => Fin.succAbove_ne p i (hp _ e)
  simp only [Function.comp_apply]
  omega

end Erdos650
