import Residual
import Lower
import Upper

theorem Phase.bounds : (∀ m ≤ 9, Phase.Good m) ∧ ¬ Phase.Good 17 :=
  ⟨Phase.through_nine, Phase.seventeen⟩

#print axioms Phase.bounds
