/-!
Finite arithmetic and rank core for the pure-three open-3N threshold attack.
No coordinate bound: the last check ranges over ranks in a 5 by 6 grid.
The integer-window and collision-fiber adapters are separate written arguments.
-/
namespace Erdos650PureThree

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warningAsError true

def profileCandidates (q : Nat) : List (Nat × Nat × Nat) :=
  (List.range q).flatMap fun l =>
    (List.range q).flatMap fun m =>
      (List.range q).filterMap fun r =>
        if decide (l ≤ r ∧ l+m+r ≤ q-1 ∧ q ≤ l*m ∧ q ≤ m*r ∧ q ≤ l*r) &&
          (List.range (q+1)).all (fun t =>
            decide (2*t*q ≤ min l r*(l*r-q)+m*t*(t+1)))
        then some (l,m,r) else none

theorem profiles14 : profileCandidates 14 = [(5,3,5)] := by decide +kernel
theorem profiles15 : profileCandidates 15 = [(5,3,6),(5,4,5)] := by decide +kernel
theorem profiles16 : profileCandidates 16 =
    [(4,4,7),(5,4,6),(5,5,5),(6,3,6)] := by decide +kernel

/-- At most one saturated size-four group; with no size-five group, a
24-collision packet on fourteen holes forces three five-collision
size-four groups and one saturated size-three group. -/
theorem residual_packet (a b c : Nat)
    (hholes : 3*a+2*b+c ≤ 11) (hcharge : 18 ≤ 5*a+3*b+c) :
    a=3 ∧ b=1 ∧ c=0 := by omega

/-- A saturated size-four group excludes another saturated one via the
cross-set intersection cap. All submaximal groups cost at least 3/5
holes per collision (double inequalities avoid division). -/
theorem no_saturated_four (h C : Nat) (hh : h≤14) (hc : 3*C≤5*h) :
    C≤23 := by omega

theorem full_five_charge_eight (h C : Nat) (hh : h≤10) (hc : 2*C≤3*h) :
    8+C≤23 := by omega

theorem full_five_charge_seven (h C : Nat) (hh : h≤10) (hc : 3*C≤5*h) :
    7+C≤23 := by omega

theorem full_five_charge_at_most_six (h C s : Nat)
    (hs : s≤1) (hh : h+3*s≤10) (hc : 3*C≤5*h) :
    6+6*s+C≤23 := by omega

/-- Upper bound on the common cross-set size for two disjoint increasing
matchings of sizes n and m with a common row and b common column ranks.
Each matching has at least a+b-size diagonal cells in the common rectangle. -/
def intersectionBound (n m a b : Nat) : Nat :=
  a*b - ((a+b-n)+(a+b-m))

def intersectionCap (n m : Nat) : Nat :=
  ((List.range (min n m+1)).flatMap fun a =>
    (List.range (min n m+1)).filterMap fun b =>
      if n==m && a==n && b==n then none
      else some (intersectionBound n m a b)).foldl max 0

theorem cross_caps :
    intersectionCap 4 4 = 6 ∧ intersectionCap 5 4 = 9 ∧
    intersectionCap 5 5 = 12 := by decide +kernel

/-- Increasing quadruples of indices. -/
def quads (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      (List.range n).flatMap fun c =>
        (List.range n).filterMap fun d =>
          if a<b ∧ b<c ∧ c<d then some [a,b,c,d] else none

/-- Cells encoded as 6*row+column. Exactly 75 increasing size-four
matchings, each determined by its row and column subsets. -/
def rankGroups : List (List Nat) :=
  (quads 5).flatMap fun rows =>
    (quads 6).map fun cols =>
      (rows.zip cols).map fun p => 6*p.1+p.2

def cross (g : List Nat) : List Nat :=
  g.flatMap fun x => g.filterMap fun y =>
    if x=y then none else some (6*(x/6)+y%6)

def disjoint (g h : List Nat) : Bool :=
  g.all fun x => !(h.contains x)

def overlap (g h : List Nat) : Nat :=
  (g.filter fun x => h.contains x).length

def candidates (g : List Nat) : List (List Nat) :=
  rankGroups.filter fun h => disjoint g h && overlap (cross g) (cross h)==6

def commonOutside (g h j : List Nat) : List Nat :=
  (cross h).filter fun x => (cross j).contains x && !((cross g).contains x)

def rankCheck : Bool :=
  rankGroups.all fun g =>
    (candidates g).all fun h =>
      (candidates g).all fun j =>
        !(disjoint h j) || decide ((commonOutside g h j).length ≤ 3)

theorem rank_group_count : rankGroups.length = 75 := by decide +kernel

/-- No pair of disjoint near-saturated size-four difference fibers can
share the required four cells outside a saturated fiber. The check
uses only ranks, not a numerical coordinate cutoff. -/
theorem rank_overlap_certificate : rankCheck = true := by decide +kernel

#print axioms profiles14
#print axioms profiles15
#print axioms profiles16
#print axioms residual_packet
#print axioms no_saturated_four
#print axioms full_five_charge_eight
#print axioms full_five_charge_seven
#print axioms full_five_charge_at_most_six
#print axioms cross_caps
#print axioms rank_group_count
#print axioms rank_overlap_certificate

end Erdos650PureThree
