# Rank-packet certificate replay

This directory targets the rank-only `PacketRanks.Coverage` premise in
`PacketWindow.lean`. The matching problem is the **open-3N** variant, not
the original 2N problem.

- `ColorGrouped.lean` proves that checking pairs only within each color
  implies the original `checkColor` predicate.
- `PacketSplit.lean` proves the exhaustiveness of splitting on a block:
  omission removes that vertex; inclusion retains only its neighbors.
  Leaves close by pool size, a coloring of the remaining pool, or an
  exact `Clash` proof on a subset of forced blocks. No search heuristic
  appears in the soundness statement.
- `packet-root-colors.tsv` contains 523 root coloring inputs, and
  `packet-root-residual.tsv` names the 49 other profiles. These counts
  are **data coverage**, not a claim all rows have been kernel replayed.
  The producer does not get to choose the block list: generated proofs
  verify that its colors cover Lean's own enumeration.
- `PacketColorFalsifiers.lean` checks a bad coloring, an empty row that
  fails enumeration coverage, and a color index outside its budget.

## Replay

Use Lean 4.33.1 and the Mathlib revision pinned in
`.github/workflows/f3-packed-semantic.yml`. With the matching Mathlib
and package build directories in `LEAN_PATH`, include your temporary
directory first, copy these source modules into it, and compile with
`lean -DwarningAsError=true -o MODULE.olean MODULE.lean` in this order:

    WindowBudget PacketRanks PacketRules PacketClosure PacketColor
    ColorGrouped PacketSplit PacketColorFalsifiers

Run `python3 -O generate_root_lean.py /path/to/temp` from any directory
using the script's repository path. Compile the generated PacketRoot*
Lean modules in small batches. Their axiom output is per theorem, not
per batch. Start with a single worker on memory-limited machines.
The generator also accepts `--n-max` for a smaller independent replay.

Reflection has **not** been used to reduce the residual roster. Abstract
regular rows admit a reversal, but the aligned restriction
`u ≠ H-1` need not be preserved. The remaining certificate work
must not fold strict rows together by this rule. The entire Coverage
premise and the fourteen-label matching endpoint remain open here.
