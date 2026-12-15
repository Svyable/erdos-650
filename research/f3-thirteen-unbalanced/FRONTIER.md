# Middle-six proof state

For a prefix P of reflection triples, set F(i) = max{z : (u,t,z) ∈ P,
u≥i}, or 0 if there is no such point. A new triple (i,t,z) with z>0 is
compatible with P exactly when z>F(i). Appending a row updates F by
coordinatewise max. Hence the two edge totals and F are sufficient state:
there is no need to keep the full prefix when testing cross-row compatibility.

`Frontier.lean` proves both statements. `MiddleSixModel.lean` transports
genuine (3,6,3) geometry to the enumerated row space and both exact edge
counts. These modules are separate from the (3,5,4) adapter and balanced
proof. With the pinned environment, first build Extremal and Regular for
`UnbalancedRankModel.lean`, then emit `MiddleSixModel.olean` and run
`lake env lean -DwarningAsError=true Frontier.lean` with that directory
prepended to LEAN_PATH. Standard axioms only.

The exact Python replay independently compresses all reachable rank prefixes.
The middle-six layer counts are 1,165,783,631,470,223,0. Other profiles retain
a final state before local reflection contradictions, which is a positive
control. No kernel-global finite computation is claimed. The remaining
middle-six step is to certify the state traversal in Lean and compose it
with the actual-window adapter.
