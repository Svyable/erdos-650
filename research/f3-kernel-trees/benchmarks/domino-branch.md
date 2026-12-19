# Forced decisions in proof-tree generation

Both experiments are off by default. They change search order only, not
the Lean checker, equations, JSON format, or set of profiles required.

- `F3_UNIT_CORE=2 F3_CACHE_CORE=1`: when all but one chosen row-block
  in a cached Farkas support already occur in the partial packet, move
  the missing block to the next decision. Its inclusion is checked with
  the original Farkas opcode; only the exclusion is searched. Reconstruct
  the witness against the actual child row list before emitting it.
- `F3_TIGHT_BRANCH=1`: if the number of live keys on either shore
  equals the number of blocks still needed, each key on that shore
  must occur. Prefer the smallest such key's candidates. Still emit a
  checked binary split; the checker does not trust the branch heuristic.

Matched generator settings:
`F3_FREEZE_COLOUR=1 F3_COLOUR_FIRST=1 F3_CACHE_PRIMAL=1 F3_CACHE_CORE=1
F3_PROJECT_SIGNS=1 F3_PROJECT_GAPS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`.
Generate with `python3 gen.py n L H s p_n_L_H_s.json`.
For the combined run add both switches above.

| Profile | Baseline nodes | Unit only | Tight only | Combined | Raw tokens baseline → combined |
| --- | ---: | ---: | ---: | ---: | ---: |
| P13_3_10_1 | 28,075 | 25,719 | 24,603 | 22,511 | 438,524 → 311,691 |
| P15_7_11_1 | 347 | 343 | 387 | 307 | 8,154 → 6,951 |

| P15_5_9_1 | 375 | 383 | 1,347 | 761 | 4,998 → 8,856 |

These are generator counts, not replay timing. Tight branching alone
increases node count on the second and third controls. Keep both off by default.

On the pinned Lean 4.33.1 / Mathlib 0df444a runner, `check.sh` passed
for baseline and combined `P15_7_11_1` with 8 required declarations,
32 audited and standard axioms only. Full sequential proof wall time
was 47.72s baseline and 47.09s combined under overlapping local load;
this is not evidence of a wall-time gain.

Negative control: on the combined JSON, the first learned-one-missing
cut has `toks[1258:1260] == [3,7]`. Set the seven encoded weights at
`1261,1263,...,1273` to zero. Split with the same defaults and run
`family-split.py --rows 128`; all generated Lean sources except
`Root.lean` are byte-identical. Lean rejects the mutated root:
`decide` proves the claimed `rootOK ... = true` false.

No new profile coverage or rung closure is claimed.
