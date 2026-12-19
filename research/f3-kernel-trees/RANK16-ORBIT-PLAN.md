# 16 labels: plan from the missing Lean goals

15 marks encode 16 labels. The ranked dispatcher has 182 cases;
134 close by direct counting, 5 more by strict reflection into a counting
case, and the other 43 form 26 independent reflection orbits.
This is scheduling, not a proof of coverage.

```bash
python3 -I -O research/f3-kernel-trees/check-ranked-plan.py
python3 -I -O research/f3-kernel-trees/ranked-coverage.py 15 --remaining "${checked_donors[@]}"
```

Pass the exact profile names whose proof modules have replayed; never
pass a profile just because generation finished. Each output line is
one independent job. Two names on a line mean either orientation can be
the donor, not that both need generation. Prefer a checked cached
orientation. Otherwise race both within a small budget, checking
generation and kernel wall time separately. Do not pick a winner on
node count alone.

On the Dec 18 cross-branch checkpoint, 29 of the 48 nontrivial
obligations were already represented by a proof or checked transport.
Using those as planning credits leaves 19 obligations in 12 jobs.
The following input reproduces that planning count; it is not an
audited import manifest for one pinned build.

```text
P15_4_8_0 P15_3_9_0 P15_3_9_1 P15_4_9_0 P15_4_9_1 P15_5_9_0 P15_5_9_1 P15_6_9_0 P15_2_10_0 P15_3_10_1 P15_5_10_1 P15_6_10_0 P15_6_10_1 P15_2_11_0 P15_2_11_1 P15_6_11_0 P15_6_11_1 P15_7_11_0 P15_7_11_1 P15_2_12_0 P15_2_12_1 P15_6_12_0 P15_7_12_1 P15_2_13_0 P15_2_13_1 P15_3_13_0 P15_3_13_1 P15_4_13_0 P15_5_13_0
```

Once a donor is ready, the existing dispatcher must still compile with
the actual `.All` imports. Do not feed these planning credits into that
build in lieu of modules. The final target is `KernelClosure.first_failure`
for open 3N, with all 182 cases accounted for and the 17-label
obstruction imported on the same pinned head. No change to the checker,
the theorem, or the submission status.

## First paired probe

On generator commit `344767de7fa3ae67d8528a5c0dd7e4360abfc1c5`,
frozen colouring with the default LP order timed out after 120 seconds
on both orientations of each of these four orbits. A separate
512-node prefix probe counted LP calls with and without
`F3_COLOUR_FIRST=1` (stopped before node 513; one generator thread):

| Pair | Forward LP calls | Reverse LP calls |
| --- | ---: | ---: |
| `P15_3_10_0` ↔ `P15_5_12_0` | 235 → 183 | 255 → 138 |
| `P15_3_11_0` ↔ `P15_4_12_0` | 257 → 75 | 249 → 81 |
| `P15_4_10_0` ↔ `P15_5_11_0` | 258 → 215 | 257 → 255 |
| `P15_4_10_1` ↔ `P15_6_12_1` | 253 → 244 | 255 → 227 |

The second pair is the best next *experiment*, not a proven replay
speedup. The prefix is biased by branch order; keep the optimization
off by default until a full exact replay wins.
