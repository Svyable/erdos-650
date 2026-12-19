# Two direct 16-label profile replays

Both exact profile theorems previously had receipts on #116. These saved inputs replay them on the current ranked v3 checker at `70506df5fc1554198f0f5141f7bf12b377386dd6`, so they are reusable on this branch without a v2 adapter. This is integration evidence, not two new mathematical closures or entire rung coverage.

| Declared profile | Nodes / vertices | Lean wall | SHA-256 of JSON |
| --- | ---: | --- | --- |
| `P15_2_10_0` | 511 / 584 | 112.203 s, 2 workers | `4d354ec28fdac147f00c7e18de5cf6453f4f16fbea5a327c7990678735c5461b` |
| `P15_6_9_0` | 125 / 241 | 37.545 s, 1 worker | `1cde408ae6216daaa624678abf298f65e8daea14ccbea9a06cc964ff7a729bc7` |

Pinned Lean 4.33.1 / Mathlib 0df444a, warnings fatal. Both runs reached All and printed `AXIOM_AUDIT_PASS 8 required, 32 audited, standard axioms only`. The audits require each `.closed` theorem. Times include interference from ongoing tree generation and are not comparative benchmarks.

```sh
# From research/f3-kernel-trees, with pinned F3_MATHLIB and F3_LEAN.
work=$(mktemp -d)
for p in 15_2_10_0 15_6_9_0; do
  gzip -dc "replay/p_${p}.json.gz" > "$work/p_${p}.json"
done
TABLE_ROWS=24 F3_FAMILY_ROWS=128 CH=350 G=4 F3_JOBS=2 \
  F3_WORK="$work/build" bash check.sh "$work"/p_*.json
```

Generation used `F3_FREEZE_COLOUR=1 F3_KEY_COVER=1 F3_CACHE_PRIMAL=1 F3_CACHE_CORE=1` with one BLAS thread per process. The prebuilt checker was reused between replays. Only these two profiles are certified by this checkpoint.
