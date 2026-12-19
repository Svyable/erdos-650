module

public import Open3N.FinalGadgets

public section

set_option warningAsError true

/-- The upper-side witness only; this does not exclude failures below 17. -/
theorem open3N_upper_smoke : Erdos650Three.f3 17 < 17 :=
  Erdos650Three.f3_seventeen_lt

#print axioms open3N_upper_smoke
