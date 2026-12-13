# (3,5,4) thirteen-label profile — dominance + certificate closure

Stacked on the unbalanced-certificates lane (#34). That lane proved the
rank adapter (`actual_unbalanced_packet`) and 116 local obstruction
certificates, and its exact replay showed every (3,5,4) rank pattern
contains a certificate — but the global enumeration was not
kernel-checked. This lane closes that gap.

## Verdict
**Candidate exact exclusion of the (3,5,4) profile** (pending exact-head
CI): `geometry_354_impossible` — no geometry with strip sizes (3,5,4)
and both cut counts 13. This is one of four residual profiles; it does
**not** prove f3(13), and (4,5,3) remains open in this stack ((4,4,4)
and (3,6,3) are separate lanes #35/#36). No novelty/priority claim.

## Mechanism
State = (left count, right count, frontier at left indices 0,1,2 only,
certificate-triple mask over the 37 triples occurring in certificates,
certificate-edge mask over 6 left edges). Weakening the frontier to
three entries and replacing a state by a dominating one (same counts,
pointwise smaller frontier, subset masks) only enlarges future choices,
so explicit dominance layers cover all possibilities:

- layer sizes 1, 93, 1737, 3564, 2833, 0;
- a transition is eligible when counts can still reach 13, the frontier
  accepts the row, and no certificate is completed;
- a completed certificate contradicts strict coordinates + `Realizes`
  by dispatch to the 116 `reflectObstructionNNN` theorems;
- each layer check is kernel `decide` (`check_layer0` … `check_layer4`),
  split by layer. The generator is not trusted; the checker in Lean is
  the proof, and `check354.py` independently replays the layers parsed
  from `Data354.lean` (PASS under `python3` and `python3 -O`, with
  group-deletion and certificate-completion falsifiers).

## Files
- `Data354.lean` — certificate triples/edges/masks, dominance layers
  grouped by counts, precomputed row information for `genRow` rows.
- `Closure354.lean` — mask algebra, frontier, eligibility/dominance
  soundness (`advance_sound`), certificate dispatch, kernel layer
  checks, assembly (`no_packet`, `geometry_354_impossible`).
- `check354.py` — independent replay + falsifiers.
  (not trusted; kept for reproducibility).

## Certification target
Lean 4.33.1, pinned Mathlib, `-DwarningAsError=true`, zero
sorry/admit/native_decide in the new files, `#print axioms` for
`geometry_354_impossible` ⊆ {propext, Classical.choice, Quot.sound}.
Exact-head CI is the evidence; do not merge on a stale head.
