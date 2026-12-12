import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic

namespace Erdos650F3Interval
open Finset

def start (t a : ℕ) : ℕ := (t / a + 1) * a

theorem start_bounds (t a : ℕ) (ha : 0 < a) :
    t < start t a ∧ start t a ≤ t+a := by
  have h := Nat.mod_add_div t a
  have hm := Nat.mod_lt t ha
  unfold start
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t/a) a]
  omega

def good (N t a : ℕ) : Prop :=
  2*a > N ∧ a < N ∧ t+3*N ≤ start t a+3*a

instance (N t a : ℕ) : Decidable (good N t a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def budget (N t a : ℕ) : ℕ :=
  if a=N then 1
  else if 2*a=N then 4
  else if good N t a then 3
  else 5

def leftIndex (N a i : ℕ) : ℕ :=
  if 2*a ≤ N then i
  else if i=0 ∨ i=2 then 0
  else if i=1 ∨ i=4 then 1
  else 2

def step (N a i : ℕ) : ℕ :=
  if 2*a ≤ N then 1
  else if i=2 ∨ i=4 then 2 else 1

def edge (N t : ℕ) (p : Σ _ : ℕ, ℕ) : ℕ × ℕ :=
  (start t p.1 + leftIndex N p.1 p.2 * p.1,
   start t p.1 + (leftIndex N p.1 p.2 + step N p.1 p.2)*p.1)

theorem budget_le_five (N t a : ℕ) : budget N t a ≤ 5 := by
  unfold budget
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem edge_gap (N t a i : ℕ) :
    (edge N t ⟨a,i⟩).2 = (edge N t ⟨a,i⟩).1 + step N a i*a := by
  simp only [edge, Nat.add_mul]
  omega

theorem step_class (N a i : ℕ) (ha : a ≤ N) :
    (step N a i = 1 ∧ step N a i*a ≤ N) ∨
    (step N a i = 2 ∧ N < step N a i*a) := by
  unfold step
  split <;> try (left; omega)
  split <;> omega

theorem local_edge_inj (N a i j : ℕ) (hi : i < 5) (hj : j < 5)
    (hl : leftIndex N a i = leftIndex N a j)
    (hs : step N a i = step N a j) : i=j := by
  by_cases h : 2*a ≤ N
  · simpa [leftIndex,h] using hl
  · interval_cases i <;> interval_cases j <;>
      simp_all [leftIndex,step,show ¬ 2*a ≤ N from h]

theorem edge_inj {N t a b i j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haN : a ≤ N) (hbN : b ≤ N)
    (hi : i < budget N t a) (hj : j < budget N t b)
    (he : edge N t ⟨a,i⟩ = edge N t ⟨b,j⟩) :
    a=b ∧ i=j := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change (edge N t ⟨a,i⟩).1 = (edge N t ⟨b,j⟩).1 at h1
  change (edge N t ⟨a,i⟩).2 = (edge N t ⟨b,j⟩).2 at h2
  have hga := edge_gap N t a i
  have hgb := edge_gap N t b j
  have hgap : step N a i*a = step N b j*b := by omega
  have hab : a=b := by
    rcases step_class N a i haN with ⟨hsa, hla⟩ | ⟨hsa,hla⟩ <;>
      rcases step_class N b j hbN with ⟨hsb,hlb⟩ | ⟨hsb,hlb⟩ <;>
      rw [hsa,hsb] at hgap <;> omega
  subst b
  have hs : step N a i = step N a j :=
    Nat.eq_of_mul_eq_mul_right ha hgap
  change start t a + leftIndex N a i*a =
    start t a + leftIndex N a j*a at h1
  have hl : leftIndex N a i = leftIndex N a j := by
    apply Nat.eq_of_mul_eq_mul_right ha
    omega
  exact ⟨rfl, local_edge_inj N a i j
    (lt_of_lt_of_le hi (budget_le_five N t a))
    (lt_of_lt_of_le hj (budget_le_five N t a)) hl hs⟩

/-- Both vertices of each allocated edge are in the integer interval. -/
theorem edge_bounds {N t a i : ℕ} (ha : 0 < a) (hN : a ≤ N)
    (hi : i < budget N t a) :
    t < (edge N t ⟨a,i⟩).1 ∧
      (edge N t ⟨a,i⟩).1 < (edge N t ⟨a,i⟩).2 ∧
      (edge N t ⟨a,i⟩).2 < t+3*N ∧
      a ∣ (edge N t ⟨a,i⟩).1 ∧ a ∣ (edge N t ⟨a,i⟩).2 := by
  obtain ⟨hlo,hup⟩ := start_bounds t a ha
  have hi5 : i < 5 := lt_of_lt_of_le hi (budget_le_five N t a)
  have hlast : start t a + (leftIndex N a i + step N a i)*a < t+3*N := by
    by_cases hsmall : 2*a ≤ N
    · by_cases heq : 2*a=N
      · have hne : a≠N := by omega
        have hnot : ¬ good N t a := by simp [good]; omega
        have hi4 : i<4 := by simpa [budget,hne,heq] using hi
        interval_cases i <;> simp [leftIndex,step,hsmall] <;> omega
      · have hn : a≠N := by omega
        interval_cases i <;> simp [leftIndex,step,hsmall] <;> omega
    · by_cases hEq : a=N
      · have hi0 : i=0 := by simpa [budget,hEq] using hi
        subst i
        simp [leftIndex,step,hsmall]
        omega
      · by_cases hg : good N t a
        · have he : 2*a≠N := by omega
          have hi3 : i<3 := by simpa [budget,hEq,he,hg] using hi
          interval_cases i <;> simp [leftIndex,step,hsmall] <;> omega
        · have h4 : start t a+3*a < t+3*N := by
            unfold good at hg
            omega
          interval_cases i <;> simp [leftIndex,step,hsmall] <;> omega
  have hspos : 0 < step N a i := by
    rcases step_class N a i hN with h|h <;> omega
  have hpos : 0 < step N a i*a := Nat.mul_pos hspos ha
  have hg := edge_gap N t a i
  refine ⟨?_, ?_, hlast, ?_, ?_⟩
  · change t < start t a + leftIndex N a i*a
    omega
  · omega
  · change a ∣ start t a + leftIndex N a i*a
    exact Nat.dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  · change a ∣ start t a + (leftIndex N a i+step N a i)*a
    exact Nat.dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)

def neigh (N t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo t (t+3*N)).filter (fun b => ∃ a ∈ S, a ∣ b)

theorem pair_budget {N t : ℕ} (S : Finset ℕ)
    (hS : ∀ a ∈ S, 0 < a ∧ a ≤ N) :
    (∑ a ∈ S, budget N t a) ≤ (neigh N t S).card.choose 2 := by
  classical
  let G := neigh N t S
  let P := S.sigma (fun a => Finset.range (budget N t a))
  have hp : P.card = ∑ a ∈ S, budget N t a := by
    simp [P,Finset.card_sigma]
  rw [← hp, ← Finset.card_product_filter_lt (s := G)]
  apply Finset.card_le_card_of_injOn (edge N t)
  · intro p hp
    obtain ⟨ha,hi⟩ := Finset.mem_sigma.mp hp
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hlo,hlt,hup,hd1,hd2⟩ :=
      edge_bounds (hS p.1 ha).1 (hS p.1 ha).2 hi'
    change t < (edge N t p).1 at hlo
    change (edge N t p).1 < (edge N t p).2 at hlt
    change (edge N t p).2 < t+3*N at hup
    have hmem : ∀ b : ℕ, t < b → b < t+3*N → p.1 ∣ b → b ∈ G := by
      intro b h1 h2 hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1,h2⟩,p.1,ha,hd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hmem _ hlo (by omega) hd1,hmem _ (by omega) hup hd2⟩,hlt⟩
  · intro p hp q hq he
    obtain ⟨ha,hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hb,hj⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hab,hij⟩ := edge_inj (hS p.1 ha).1 (hS q.1 hb).1
      (hS p.1 ha).2 (hS q.1 hb).2 (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
    cases p
    cases q
    simp_all

#print axioms start_bounds
#print axioms edge_inj
#print axioms edge_bounds
#print axioms pair_budget
end Erdos650F3Interval
