import Lean

/-!
# Nine-hit anchor: the gap-budget cut

Integer-coordinate core. The full real-window adapter must still construct
and count the injective charges. Research direction and upper/lower-bound
pincer: Sven Hardy Benson (Svyable).
-/

namespace Erdos650NineHit

/-- A long charge crosses its anchor midpoint. If one endpoint has
self-opposite residue modulo the anchor, the pair has equal residues and
cannot be used. Here `2*x` and `x+y` are the two divisible coordinates. -/
theorem long_pair_same_residue {d x y : Int}
    (hx : d ∣ 2 * x) (hmid : d ∣ x + y) : d ∣ y - x := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hmid
  refine ⟨b - a, ?_⟩
  rw [Int.mul_sub, ← ha, ← hb]
  omega

/-- Admissible signed displacement of a short charge. -/
def Short (N g : Int) : Prop := 3 * N ≤ 10 * g ∧ g ≤ N

def ShortEdge (N x y : Int) : Prop := Short N (y - x) ∨ Short N (x - y)

def FullShort (N a b x : Int) : Prop :=
  ShortEdge N 0 x ∧ ShortEdge N a x ∧ ShortEdge N b x

/-- Both endpoint caps constrain a fully adjacent mark to the central
strip; the middle mark forbids that whole strip. -/
theorem regular_no_full_neighbor {N d x : Int}
    (hd : 0 < d) (hlo : 3 * d ≤ N) (hhi : 3 * N ≤ 10 * d) :
    ¬ FullShort N (3 * d) (6 * d) x := by
  unfold FullShort ShortEdge Short
  omega

def BoundaryShape (d a b : Int) : Prop :=
  (a = 2 * d ∧ b = 5 * d) ∨ (a = 3 * d ∧ b = 5 * d) ∨
  (a = 2 * d ∧ b = 3 * d) ∨ (a = d ∧ b = 3 * d)

def Gap (N g : Int) : Prop := Short N g ∨ (3 * N ≤ 2 * g ∧ g ≤ 2 * N)

def Edge (N x y : Int) : Prop := Gap N (y - x) ∨ Gap N (x - y)

/-- In each exceptional seam shape, fully adjacent marks lie in one short
interval. Even a long charge cannot connect two of them. -/
theorem boundary_no_edge {d a b x y : Int}
    (hd : 0 < d) (hs : BoundaryShape d a b)
    (hx : FullShort (3 * d) a b x) (hy : FullShort (3 * d) a b y) :
    ¬ Edge (3 * d) x y := by
  unfold BoundaryShape at hs
  unfold FullShort ShortEdge Short at hx hy
  unfold Edge Gap Short
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Offset lattice in units of half the anchor step. The left endpoint
is excluded, and 17 positive offsets exclude the right endpoint at 18. -/
def boundaryOffs (s : Nat) : List Nat :=
  (List.range 17 |>.map (fun j => s + j + 1)).filter
    (fun j => j % 2 == 1 && (j % 3 == 0 || j % 5 == 0))

theorem boundary_phase_table :
    [3, 9, 15, 21, 27].map boundaryOffs =
      [[5, 9, 15], [15, 21, 25], [21, 25, 27], [25, 27, 33, 35], [33, 35, 39]] := by
  decide

def pairs (n : Nat) : Nat := n * (n - 1) / 2

theorem count_forces_six (q u slots : Nat)
    (hu₃ : 3 ≤ u) (hu₆ : u ≤ 6) (hq₁ : 10 + u ≤ q) (hq₂ : q ≤ 16)
    (hs : slots ≤ 5) (hc : q ≤ slots + (pairs u - 3)) :
    u = 6 ∧ q = 16 := by
  have small : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
  rcases small with rfl | rfl | rfl | rfl <;> simp [pairs] at hc <;> omega

theorem cross_pair_cap (good cross inside : Nat)
    (hg : good ≤ 3) (hc : cross + (3 - good) ≤ 9)
    (hi : inside + pairs good ≤ 3) : cross + inside ≤ 10 := by
  have small : good = 0 ∨ good = 1 ∨ good = 2 ∨ good = 3 := by omega
  rcases small with rfl | rfl | rfl | rfl <;> simp [pairs] at hc hi <;> omega

theorem nine_hit_ledger (q u slots good cross inside : Nat)
    (hu₃ : 3 ≤ u) (hu₆ : u ≤ 6) (hq₁ : 10 + u ≤ q) (hq₂ : q ≤ 16)
    (hs : slots ≤ 5) (hc : q ≤ slots + (pairs u - 3))
    (hjoin : u = 6 → q ≤ slots + (cross + inside))
    (hg : good ≤ 3) (hcross : cross + (3 - good) ≤ 9)
    (hinside : inside + pairs good ≤ 3) : False := by
  obtain ⟨hu, _⟩ := count_forces_six q u slots hu₃ hu₆ hq₁ hq₂ hs hc
  have hcap := cross_pair_cap good cross inside hg hcross hinside
  have h := hjoin hu
  omega

/-- At the aligned seam, if all other labels exceed the anchor step,
short charges have strict lower endpoint d. -/
def StrictAnchorEdge (d x y : Int) : Prop :=
  (d < y - x ∧ y - x ≤ 3 * d) ∨ (d < x - y ∧ x - y ≤ 3 * d)

theorem seam_two_fixed_no_edge {d x y : Int}
    (hx₁ : StrictAnchorEdge d 0 x) (hx₂ : StrictAnchorEdge d (3 * d) x)
    (hy₁ : StrictAnchorEdge d 0 y) (hy₂ : StrictAnchorEdge d (3 * d) y) :
    ¬ (StrictAnchorEdge d x y ∨ (9 * d ≤ 2 * (y - x) ∧ y - x ≤ 6 * d) ∨
        (9 * d ≤ 2 * (x - y) ∧ x - y ≤ 6 * d)) := by
  unfold StrictAnchorEdge
  unfold StrictAnchorEdge at hx₁ hx₂ hy₁ hy₂
  omega

/-- With two forced marks there are four free marks and at most four
commensurate slots. -/
theorem two_fixed_nine_hit_ledger (q u slots good cross inside : Nat)
    (hu₂ : 2 ≤ u) (hu₆ : u ≤ 6) (hq₁ : 10 + u ≤ q) (hq₂ : q ≤ 16)
    (hs : slots ≤ 4) (hc : q ≤ slots + (pairs u - 1))
    (hjoin : u = 6 → q ≤ slots + (cross + inside))
    (hg : good ≤ 4) (hcross : cross + (4 - good) ≤ 8)
    (hinside : inside + pairs good ≤ 6) : False := by
  have hu : u = 6 := by
    have small : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl <;> simp [pairs] at hc <;> omega
  have hcap : cross + inside ≤ 11 := by
    have small : good = 0 ∨ good = 1 ∨ good = 2 ∨ good = 3 ∨ good = 4 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl <;>
      simp [pairs] at hcross hinside <;> omega
  have h := hjoin hu
  omega

/-- Ratio step used to show that a second smaller label cannot share
three hits with the nine-hit anchor. q is the reduced denominator of d/f. -/
theorem smaller_step_ratio {p q : Nat} (hlt : q < p) (hnear : 9 * p ≤ 10 * q) :
    9 ≤ q := by omega

/-- Negative control: the range cap is load-bearing. -/
theorem wider_window_full_neighbor : FullShort 10 6 12 3 := by
  unfold FullShort ShortEdge Short
  omega

/-- Negative control: weakening the strict seam permits the two
interior anchor multiples, and the connecting gap is admissible. -/
theorem weak_seam_counterexample :
    FullShort 3 0 3 1 ∧ FullShort 3 0 3 2 ∧ Edge 3 1 2 := by
  unfold FullShort ShortEdge Short Edge Gap
  unfold Short
  omega

#print axioms long_pair_same_residue
#print axioms regular_no_full_neighbor
#print axioms boundary_no_edge
#print axioms boundary_phase_table
#print axioms nine_hit_ledger
#print axioms seam_two_fixed_no_edge
#print axioms two_fixed_nine_hit_ledger
#print axioms smaller_step_ratio
#print axioms wider_window_full_neighbor
#print axioms weak_seam_counterexample

end Erdos650NineHit
