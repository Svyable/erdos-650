import ColorGrouped

namespace PacketRanks
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

/-- A bad assignment cannot hide a compatible pair in a single color. -/
example : checkGrouped 1 ((enum 9 2 7 false).map fun b => (b,0)) = false := by
  decide

/-- A valid-color prefix cannot masquerade as coverage of the full enum. -/
example : ([] : List (Block × Nat)).map Prod.fst ≠ enum 9 2 7 false := by decide

/-- A color class number outside its budget is refused. -/
example : checkGrouped 9 [(⟨0,2,7,0,2,7⟩, 9)] = false := by decide
end PacketRanks
