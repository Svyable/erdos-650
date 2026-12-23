import Base

noncomputable section
open Finset
namespace Phase

def Hit (p d y : ℝ) : Prop := ∃ z : ℤ, y = p + z * d

def Good (m : ℕ) : Prop :=
  ∀ (x N : ℝ), 0 < N → ∀ p d : Fin m → ℝ, Function.Injective d →
  (∀ i, 0 < d i ∧ d i ≤ N) →
  ∃ f : Fin m → ℝ, Function.Injective f ∧
    ∀ i, x < f i ∧ f i < x + 3*N ∧ Hit (p i) (d i) (f i)

def prev (p d t : ℝ) : ℝ := p + ⌊(t-p)/d⌋ * d

theorem cross (p d t : ℝ) (hd : 0 < d) :
    prev p d t ≤ t ∧ t < prev p d t + d ∧
    Hit p d (prev p d t) ∧ Hit p d (prev p d t + d) := by
  unfold prev
  have h := (le_div_iff₀ hd).mp (Int.floor_le ((t-p)/d))
  have g := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((t-p)/d))
  refine ⟨by linarith, by linarith, ⟨_,rfl⟩, ⟨⌊(t-p)/d⌋+1, ?_⟩⟩
  push_cast
  ring

variable {ι : Type} (x N : ℝ) (p d : ι → ℝ)

def edge (t : ℝ) (i : ι) := (prev (p i) (d i) t, prev (p i) (d i) t + d i)

theorem edge_inj (hd : Function.Injective d) (t : ℝ) :
    Function.Injective (edge p d t) := by
  intro i j e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [edge] at a b
  apply hd
  linarith

def menu (i : ι) : Finset ℝ :=
  let a := edge p d (x+N) i
  let b := edge p d (x+2*N) i
  ({a.1,a.2,b.1,b.2} : Finset ℝ).filter (· < x+3*N)

theorem sound (h : ∀ i, 0 < d i ∧ d i ≤ N) (i : ι) (y : ℝ)
    (hy : y ∈ menu x N p d i) :
    x < y ∧ y < x+3*N ∧ Hit (p i) (d i) y := by
  obtain ⟨a,b⟩ := h i
  obtain ⟨_,u,v,w⟩ := cross (p i) (d i) (x+N) a
  obtain ⟨_,r,s,t⟩ := cross (p i) (d i) (x+2*N) a
  obtain ⟨e,lt⟩ := mem_filter.mp hy
  simp only [edge, mem_insert, mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨by linarith,lt,v⟩
  · exact ⟨by linarith,lt,w⟩
  · exact ⟨by linarith,lt,s⟩
  · exact ⟨by linarith,lt,t⟩
