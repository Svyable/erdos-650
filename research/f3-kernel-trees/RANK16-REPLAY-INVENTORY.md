# 16-label replay inventory

The target is `KernelClosure.first_failure` (open 3N only). Build backward
from `RankedRank15`, and forward from the archived donor trees. A file path
is a plausible replay input, not a proof receipt.

## Inputs already archived

These 14 distinct compressed inputs are listed in the changed-file inventory
of #121. Use the `344767de7fa3ae67d8528a5c0dd7e4360abfc1c5` integration
checkout for the archived inputs, not the current contents of an unpinned
branch. Paths are relative to `research/f3-kernel-trees/`.

- `replay/p_15_2_10_0.json.gz`
- `replay/p_15_2_11_0.json.gz`
- `replay/p_15_2_12_0.json.gz`
- `replay/p_15_2_13_0.json.gz`
- `replay/p_15_3_13_1.json.gz`
- `replay/p_15_3_9_0.json.gz`
- `replay/p_15_4_8_0.json.gz`
- `replay/p_15_5_9_1.json.gz`
- `replay/p_15_6_9_0.json.gz`
- `replay/pending/p_15_4_9_0.json.gz`
- `replay/pending/p_15_6_11_1.json.gz`
- `samples/n15-mixed-key/p_15_4_9_1.json.gz`
- `samples/n15-mixed-key/p_15_5_9_0.json.gz`
- `samples/n15-mixed-key/p_15_6_10_1.json.gz`

The dispatcher assigns those inputs to 24 of the 43 cases that
require donor proofs (including reflections). The other 5 of the 48 hard
profiles close by strict reflection into a direct counting case; these are not
extra donor files. This reconstructs the earlier 29/48 planning ledger without
claiming 29 proofs have replayed on one head.

## Next checks

1. Stage each raw JSON, checking the published raw SHA-256 where present.
   Replay the selected donor files on one pinned checker version. Accept
   `.All` only after the named Lean theorem and standard-axiom audit pass.
2. Add successful donor tokens from #128 and #129 only after their named
   replay and mirror audit. One passing orientation suffices per pair;
   failure logs are not replay inputs.
3. Emit and compile `RankedRank15` with the actual donor imports. Then
   use `bash compose-ranked-top.sh WORKDIR` with the pinned Mathlib and
   lower rungs in the same workspace. Removing a donor for a two-member
   orbit must leave both cases uncovered if neither orientation remains.

No closure claim is made by this inventory.


## Verified receipts not yet integrated into the common build

| Named closure | Exact-head run | Artifact |
| --- | --- | --- |
| `P15_3_12_1.ranked_closed` from `P15_4_13_1.closed` | [50443307974](https://github.com/Svyable/erdos-650/actions/runs/50443307974) | 17291622968 |
| `P15_3_11_1.ranked_closed` from `P15_5_13_1.closed` | same (head `38aeaf9`, wrong-endpoint mutations rejected) | 17292261995 |
| `P15_3_12_0.closed` | [50433211003](https://github.com/Svyable/erdos-650/actions/runs/50433211003) (head `89173e8`) | 17289269973 |
| `P15_6_12_1.closed` | same (strict mirror `P15_4_10_1` still needs its concrete instance) | 17288474455 |
| `P15_5_10_0.closed` | [50440386884](https://github.com/Svyable/erdos-650/actions/runs/50440386884) (head `24de99e`) | 17291506214 |

The receipts establish the listed declarations; the common replay still has
to compile their imports under the same checker and cover every remaining
profile. Do not substitute the existence of a receipt for a Lean import.
