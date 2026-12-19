# Ranked-window dispatch

For rank 15 (16 labels), ordinary left/right counts leave 48 profiles needing
work. The new ranked dispatcher lists 26 independent tree donors: 15 loose and
11 strict. Under the previous loose-only symmetry the list had 38 donors.
This compares required donor counts, not measured wall time or the number of
certificates already on any branch.

For the strict profiles, 23 pass the direct key counts. Reflection of the
actual integer window (not of an arbitrary packet model) sends five of those
23 to cases that fail a key count, and seven pairs can each use either member's
tree. The other four are self-mirror cases. The dispatcher prefers available
direct trees, so existing certificates need not be regenerated.

```sh
python3 research/f3-kernel-trees/ranked-coverage.py 15 --required
python3 research/f3-kernel-trees/ranked-coverage.py 15 OUTDIR P15_... ...
```

Build `StrictReflect` after `TreeSound`, `RankedRung` after `RungApex` and
`StrictReflect`, then `RankedRank15` after `PacketMirror` and the requested
profile modules. The final theorem is `KernelBridge.first_failure_of_ranked_top`:
it needs prior coverage through 14 marks and the exact rank-15 dispatcher.
The existing driver and CI are unchanged.

Checked warning-fatal with Lean 4.33.1 and Mathlib 0df444a: full rank-6 dispatch;
rank-15 instance layer with genuine strict and loose donors P15_4_9_1 and
P15_5_9_0, including their mirrors and all five counted strict cases. The same
rank-15 input was rejected by the full coverage assembly for omitted
profiles. New audited theorem dependencies are standard axioms only. This
does not establish complete rank-15 coverage or the 17-label threshold.

## Combine the two upper rungs

With `Coverage.olean` (ordinary coverage at 13 marks), `Rank14.olean`
(the ordinary 14-mark rung), and `RankedRank15.olean` (the reflected
15-mark rung) on the same pinned Lean path:

```sh
targets=$(F3_NMAX=15 F3_COMPOSE_RANKED=1 python3 closure.py "$WORK")
(cd "$WORK" && lean -DwarningAsError=true -o Closure.olean Closure.lean > Closure.log)
python3 audit.py "$WORK" $targets
```

This requires the imported coverage proofs, not receipts or profile counts.
The resulting declarations, if the complete build succeeds, are
`KernelClosure.ranked_covers`, `KernelClosure.f3_exact` through 16 labels,
and `KernelClosure.first_failure` at 17. Old closure modes are unchanged.

Control on pinned Lean 4.33.1 / Mathlib 0df444a: composed real coverage at
4 marks, ordinary Rank5, and RankedRank6 end to end. Both declarations passed
the standard-only audit (2 required, 76 audited). Removing just
`RankedRank6.olean` caused the import to fail. The rank-15 assembly is
not yet certified by this control.

## Apply ranked reflection to both upper rungs

If the 14-mark proof is available as the ranked dispatcher instead of the
ordinary rank proof, add `F3_COMPOSE_RANKED_LOWER=1` to the command above.
Keep ordinary `Coverage.olean` at 13 marks. Compile `RankedRank14.lean`
and `RankedRank15.lean` on the same pinned imports and use both checked
objects. This does not change the final required theorem or its axioms.

The preferred independent 14-mark donor list has 20 entries in this mode.
Against the 34 reported Lean closures in #122 at
`617cc0d093f274810274d0929a5fe3111578607f`, the ranked emitter supplies
154 of 156 instances. The only omitted cases are `P14_4_10_0` and
`P14_4_11_1`. The older third obligation, `P14_4_10_1`, can instead
use the checked strict mirror `P14_5_11_1`. This is a manifest calculation
against the reported closures, not a substitute for their imported proofs.
In particular, the #122 ledger does not itself ship those .olean files.

Pinned Lean control: compiled real coverage through rank 8, both ranked
dispatchers (ranks 9 and 10), and the generated closure with warnings fatal.
The final coverage and exact-value theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`. Hiding the penultimate
`RankedRank9.olean` forced the closure build to fail at its first import.
The control does not certify full rank 14 or 15.
