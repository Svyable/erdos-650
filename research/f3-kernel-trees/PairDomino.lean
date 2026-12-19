import TreeDefs

set_option autoImplicit false

namespace KernelTree
namespace PairDomino

/-- Two equal-length two-step paths ending at the same mark share their start.
For the first row the middle mark is its second mark; for the second row it is
the join between the two three-term progressions. No width assumption is used. -/
theorem shared_two_step_starts {a aMid aPrev b bNext bMid bAfter last : Int}
    (aE1 : aMid - 2 * aPrev + a = 0)
    (aE3 : last - aMid - aPrev + a = 0)
    (bE1 : bMid - 2 * bNext + b = 0)
    (bE2 : bAfter - bMid - bNext + b = 0)
    (bE3 : last - bAfter - bNext + b = 0)
    (sameMiddle : aMid = bMid) :
    aPrev = b := by
  omega

/-- The same equality is impossible at distinct ranks in a legal packet. -/
theorem reject_shared_two_step_starts {x : Nat → Int} {a p m b u v j : Nat}
    (order : ∀ {i k : Nat}, i < k → x i < x k) (distinct : p ≠ b)
    (aE1 : x m - 2 * x p + x a = 0)
    (aE3 : x j - x m - x p + x a = 0)
    (bE1 : x m - 2 * x u + x b = 0)
    (bE2 : x v - x m - x u + x b = 0)
    (bE3 : x j - x v - x u + x b = 0) :
    False := by
  have h : x p = x b := shared_two_step_starts aE1 aE3 bE1 bE2 bE3 rfl
  by_cases hp : p < b
  · exact (Int.ne_of_lt (order hp)) h
  · have hb : b < p := by omega
    exact (Int.ne_of_lt (order hb)) h.symm

def aBlock : Block := ⟨0, 3, 5, 3, 5, 11⟩
def bBlock : Block := ⟨1, 4, 5, 5, 6, 11⟩

/-- Existing tag-3 payload, no new opcode or change to compatibility. -/
def payload : List (Nat × Nat) :=
  [(9, 2), (10, 2), (66, 2), (68, 1), (82, 1), (83, 2), (84, 2)]

theorem pair_compatible : compatB aBlock bBlock = true := by decide

theorem payload_accepted :
    farkasN 15 3 11 false [aBlock, bBlock] payload = true := by decide

/-- A zero row combination is not a contradiction if its positive RHS is removed. -/
theorem payload_without_frame_rejected :
    farkasN 15 3 11 false [aBlock, bBlock] (payload.drop 2) = false := by decide

theorem reversed_payload_rejected :
    farkasN 15 3 11 false [bBlock, aBlock] payload = false := by decide

/-- Two generated controls with nonadjacent pair rows in the selected list. -/
theorem embedded_payload_one :
    farkasN 15 7 11 true
      [⟨5, 7, 9, 7, 9, 11⟩, ⟨4, 7, 10, 7, 10, 14⟩,
       ⟨5, 8, 10, 8, 10, 13⟩, ⟨6, 8, 9, 9, 10, 11⟩]
      [(14, 2), (114, 1), (115, 2), (116, 2), (66, 2), (68, 1)] = true := by decide

theorem embedded_payload_two :
    farkasN 15 7 11 true
      [⟨6, 8, 9, 8, 9, 11⟩, ⟨4, 7, 10, 7, 10, 14⟩,
       ⟨5, 8, 10, 8, 10, 13⟩, ⟨5, 7, 9, 9, 10, 11⟩]
      [(13, 2), (14, 2), (15, 2), (114, 1), (115, 2), (116, 2),
       (66, 2), (68, 1)] = true := by decide

#print axioms embedded_payload_one
#print axioms embedded_payload_two

#print axioms shared_two_step_starts
#print axioms reject_shared_two_step_starts
#print axioms pair_compatible
#print axioms payload_accepted
#print axioms payload_without_frame_rejected
#print axioms reversed_payload_rejected

end PairDomino
end KernelTree
