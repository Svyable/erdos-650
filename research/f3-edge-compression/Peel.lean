import GraphDeficit
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Prod

/-! Executable elimination of graph and label choices at fixed coordinates. -/
set_option autoImplicit false
namespace ThreeEdge
open Finset

variable {n : ℕ}
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def initial (N : ℤ) (x : Fin n → ℤ) : Edges n :=
  univ.filter fun p => x p.1 < x p.2 ∧ x p.2 ≤ x p.1 + N

def prune (N : ℤ) (x : Fin n → ℤ) (E : Edges n) : Edges n :=
  E.filter fun p =>
    (x p.1 + x p.1 ≤ x p.2 ∨ ∃ k, (k,p.1) ∈ E ∧ x p.1 + x p.1 = x p.2 + x k) ∧
    (3*N + x p.1 ≤ x p.2 + x p.2 ∨ ∃ k, (p.2,k) ∈ E ∧ x p.2 + x p.2 = x p.1 + x k)

def peel (N : ℤ) (x : Fin n → ℤ) : ℕ → Edges n → Edges n
  | 0, E => E
  | k+1, E => if prune N x E = E then E else peel N x k (prune N x E)

def core (N : ℤ) (x : Fin n → ℤ) :=
  peel N x (initial N x).card (initial N x)

def gaps (N : ℤ) (x : Fin n → ℤ) :=
  (core N x).image fun p => x p.2 - x p.1

variable {x : Fin n → ℤ} {N : ℤ}

private theorem fixed (k : ℕ) (E : Edges n) (h : E.card ≤ k) :
    peel N x k E ⊆ E ∧ prune N x (peel N x k E) = peel N x k E := by
  induction k generalizing E with
  | zero =>
    have e : E = ∅ := card_eq_zero.mp (by omega)
    simp [peel,e,prune]
  | succ k ih =>
    rw [peel]
    split
    · exact ⟨fun _ h => h,by assumption⟩
    next ne =>
      have s : prune N x E ⊆ E := filter_subset _ _
      have t := card_lt_card (show prune N x E ⊂ E from
        ⟨s,fun r => ne (Finset.Subset.antisymm s r)⟩)
      obtain ⟨p,q⟩ := ih (prune N x E) (by omega)
      exact ⟨p.trans s,q⟩

private theorem survives {G : Graph n} (m : Model G N x)
    (k : ℕ) (E : Edges n) (h : ∀ i j, G.edge i j → (i,j) ∈ E) :
    ∀ i j, G.edge i j → (i,j) ∈ peel N x k E := by
  induction k generalizing E with
  | zero => exact h
  | succ k ih =>
    rw [peel]
    split
    · exact h
    · apply ih
      intro i j e
      refine mem_filter.mpr ⟨h i j e,?_,?_⟩
      · rcases m.prev i j e with l|⟨r,p,q⟩
        · exact .inl l
        exact .inr ⟨r,h _ _ p,q⟩
      · rcases m.next i j e with l|⟨r,p,q⟩
        · exact .inl l
        exact .inr ⟨r,h _ _ p,q⟩

theorem graph_iff (pos : 0 < N) (inside : ∀ i, 0 < x i ∧ x i < 3*N)
    (inj : Function.Injective x) :
    (∃ G : Graph n, Model G N x) ↔ n < (gaps N x).card := by
  classical
  constructor
  · rintro ⟨G,m⟩
    have h : ∀ i j, G.edge i j → (i,j) ∈ core N x :=
      survives m _ _ (fun i j e => mem_filter.mpr ⟨mem_univ _,m.step i j e⟩)
    let f : Fin (n+1) → gaps N x := fun i =>
      ⟨x (G.dst i) - x (G.src i),mem_image.mpr ⟨_,h _ _ (G.used i),rfl⟩⟩
    have fi : Function.Injective f := fun _ _ e => m.different (congrArg Subtype.val e)
    have t := Fintype.card_le_of_injective f fi
    simp only [Fintype.card_fin,Fintype.card_coe] at t
    exact t
  · intro lt
    let e := (Fintype.equivFinOfCardEq (show Fintype.card (gaps N x) = (gaps N x).card by simp)).symm
    have rep (i : Fin (n+1)) : ∃ p ∈ core N x, x p.2 - x p.1 = (e (Fin.castLE lt i)).val :=
      mem_image.mp (e (Fin.castLE lt i)).property
    choose p hp eq using rep
    let G : Graph n := ⟨fun i j => (i,j) ∈ core N x, fun i => (p i).1,fun i => (p i).2,hp⟩
    obtain ⟨s,t⟩ : core N x ⊆ initial N x ∧ prune N x (core N x) = core N x :=
      fixed (N := N) (x := x) _ (initial N x) le_rfl
    have valid (i j) (h : G.edge i j) : (i,j) ∈ prune N x (core N x) := by rw [t]; exact h
    refine ⟨G,pos,inside,inj,fun _ _ h => (mem_filter.mp (s h)).2,
      fun i j h => (mem_filter.mp (valid i j h)).2.1,
      fun i j h => (mem_filter.mp (valid i j h)).2.2,?_⟩
    intro i j he
    change x (p i).2 - x (p i).1 = x (p j).2 - x (p j).1 at he
    rw [eq,eq] at he
    have u : Fin.castLE lt i = Fin.castLE lt j := e.injective (Subtype.ext he)
    have hv := congrArg Fin.val u
    exact Fin.ext hv
end ThreeEdge
#print axioms ThreeEdge.graph_iff
