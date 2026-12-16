# Open-3N first failure: full solver sweep at 14, 15 and 16 labels

**Label: external solver receipt, not a Lean proof.** z3 `unsat` answers are not
kernel-checked certificates, and the solver model rests on reductions that are not
all proved in Lean. Nothing here proves `f3 14 = 14`, `f3 15 = 15` or `f3 16 = 16`.
The original open-2N problem is separate. No priority claim.

## Result

Every first-failure profile at `q = 14, 15, 16` labels returned `unsat`, with no
timeout: 210 cases (37 at 14, 74 at 15, 99 at 16), about 8,100 CPU-seconds,
longest case 327 s. No case returned `sat` or `unknown`.

This includes the six 16-label cases that `research/f3-first-failure/README.md`
lists as unresolved after 8-second runs: regular (4,6,5) flags 00, (5,5,5) 00,
(4,7,4) 00 and 01, aligned (4,8,3) 11 and (5,6,4) 11. With a 30-minute cap they
returned `unsat` in 130, 340, 546, 111, 35 and 35 seconds.

## What changed from the earlier runs

* Every regular profile is run with all four boundary flag pairs and every aligned
  profile with flags (1,1). No half-phase anchor is added, so the sweep does **not**
  use the boundary-reflection reduction.
* The model is otherwise the earlier one: the PR #51 base formula
  (`full_menu.smt`), coupled second-cut transport, the max-label anchor and the top
  three sliding spans (`strengthen.problem(..., use_coupled=True, span='top')`).

## What a Lean proof still needs

1. Lean proofs that a first-failure deficit at `q ≤ 16` satisfies this model: the
   profile list (`full_menu.profiles`), the first-cut edge encoding with ownership,
   the anchor, the coupled transport and the sliding spans (the last uses
   minimality, so it fits a strong induction from `f3 13 = 13`).
2. A proof-producing search for each of the 210 cases (branching on edge choices,
   Farkas certificates at the leaves) checked by the kernel.

With `f3 16 = 16`, main already gives the exact threshold:
`Erdos650Dilation.good_downward` covers every smaller size and
`f3_seventeen_lt` supplies the 17-label failure.

## Replay

```sh
python3 research/f3-sixteen-sweep/make_jobs.py        # writes jobs.txt (210 lines)
export LD_LIBRARY_PATH=/path/containing/libz3.so.4    # z3 5.5.0 (z3-solver from PyPI) was used
cd research/f3-sixteen-sweep
xargs -P4 -I{} sh -c 'python3 sweep.py {} 1800000 >> results.jsonl' < jobs.txt
python3 check_results.py                              # 210 cases, all unsat
```
