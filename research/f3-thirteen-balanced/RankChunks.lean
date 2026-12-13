import RankSearch
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Erdos650Twelve.BalancedRank

def searchOuter (A : List (List Triple)) : Bool :=
  survives [A, choices 5, choices 6, choices 7] [] 3 3

theorem searchOuter_append (A B : List (List Triple)) :
    searchOuter (A ++ B) = (searchOuter A || searchOuter B) := by
  simp [searchOuter, survives, List.any_append]

theorem searchOuter_take_drop (A : List (List Triple)) (n : Nat) :
    searchOuter A = (searchOuter (A.take n) || searchOuter (A.drop n)) := by
  rw [← searchOuter_append, List.take_append_drop]

def searchSuffix (n : Nat) : Bool := searchOuter ((choices 4).drop n)

theorem suffix_step (n k : Nat)
    (hc : searchOuter (((choices 4).drop n).take k) = false)
    (hs : searchSuffix (n+k) = false) :
    searchSuffix n = false := by
  unfold searchSuffix at *
  rw [searchOuter_take_drop _ k, List.drop_drop, hc, hs]
  rfl

theorem suffix_end : searchSuffix 295 = false := by decide +kernel

#print axioms suffix_step
#print axioms suffix_end
end Erdos650Twelve.BalancedRank
