import TreeDefs

/-! The kernel, not the exporter, decides if a replacement covers the live set. -/

namespace KernelTree

/-- A proved cover survives an enlargement. The enlarged family still has to
    pass the existing independence check; cardinality alone is not enough. -/
theorem liveCover_of_supermask {live small large : Nat}
    (cover : Nat.land live small = live) (subset : Nat.land small large = small) :
    Nat.land live large = live := by
  calc
    Nat.land live large = Nat.land (Nat.land live small) large := by rw [cover]
    _ = Nat.land live (Nat.land small large) := Nat.and_assoc live small large
    _ = live := by rw [subset, cover]

private def p : Prof := ⟨3, 1, 2, false⟩

-- One family with bits 0, 1 and 2 covers both live vertices 0 and 1.
theorem familyShadow_superset_control :
    dfs p [] .nil 0 3 7 1 [] 1 [] 3 [7, 1, 0] = some [] := by
  decide +kernel

-- Replacing it by the smaller family {0} drops live vertex 1.
theorem familyShadow_missing_vertex_control :
    dfs p [] .nil 0 3 1 1 [] 1 [] 3 [7, 1, 0] = none := by
  decide +kernel

-- Equal cardinalities are not a substitute for containment: {0,2} also fails.
theorem familyShadow_same_size_control :
    dfs p [] .nil 0 3 5 1 [] 1 [] 3 [7, 1, 0] = none := by
  decide +kernel

end KernelTree

#print axioms KernelTree.liveCover_of_supermask
#print axioms KernelTree.familyShadow_superset_control
#print axioms KernelTree.familyShadow_missing_vertex_control
#print axioms KernelTree.familyShadow_same_size_control
