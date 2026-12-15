# Open-3N first-failure threshold: reduction through sixteen

**Conditional implication, not a resolution.** `PacketRanks.assembled_first_failure`
connects the existing seventeen-label witness to the exact theorem
`IsLeast {m : ℕ | f3 m < m} 17` from the single unproved premise `PacketRanks.Coverage`.
It uses the canonical `Good`/`f3` from the witness package, preserves open
endpoints for arbitrary real starts, and permits Hall deficits of every size
through sixteen. The original open-2N theorem is separate.

## New proofs
- The old ordered-packet reduction (#72) used at most three middle multiples.
  The generalized shape retains distinct second and penultimate middle ranks
  when the menu is longer; neither the first-cut nor the last-cut progression
  is dropped. Alignment and exceptional-label deletion remain explicit.
- A uniform cut budget shows at most four middle multiples for at most fifteen
  marks, even after the aligned deletion. The search reduction uses a weaker
  ordered shape, so it does not depend on this cap.
- `Refute.sound` verifies the three proof-producing rules (lift partial clashes,
  bound extensions by a coloring, branch on a vertex). `Search.cellCaps`
  certifies the first- and last-cut capacity filters used by the external search.
- `assembled_first_failure` composes with #45 at its pinned proof head. Feeding
  it a proof of `Coverage` is the one remaining mathematical obligation.

## Replay and scope
The dedicated workflow builds the proof with existing Lean 4.33.1 and pinned
Mathlib, fatal warnings, and a standard-axiom audit. Local replay passed.
`gap15full.cpp` is an **external exploratory search**, not the kernel certificate.
`./gap15 --controls` checks a realizable AP configuration and a conflicting
rectangle. `./gap15 --14` is the complete forward search at fourteen marks;
all 37 profiles passing the cut bounds returned contradictions, as recorded in
`rank14-forward.txt`. `./gap15 --15` is the separate fifteen-mark search; no
completion claim is made here. The certificate driver has not yet emitted and
replayed the full profile trees. No historical priority claim or registry action.

Credit: this extends the existing Svyable #72 packet work and composes with
Sven Hardy Benson's #45 witness package. No external code is copied.

