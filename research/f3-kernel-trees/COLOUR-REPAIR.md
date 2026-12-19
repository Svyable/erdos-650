# Ordinary-colour repair

`F3_REPAIR_COLOUR=1` is opt-in. When a colouring has exactly as many
classes as the residual target, try eliminating one of its two smallest
classes by direct placements or one displacement per vertex. The emitted
leaf is the existing tag 7; there is no new trusted checker or arithmetic
assumption. The value of an independent-class partition is an upper bound
on the size of a clique, not a test that the profile is realizable.

At the pinned #132 source base, with the ordinary default search order,
P15_5_9_1 fell from 3,093 to 2,785 nodes (1,528 to 1,374 primal LP calls);
148 leaves used a repair. Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, built the complete repaired
`P15_5_9_1.closed` with warnings fatal and only `propext`,
`Classical.choice`, and `Quot.sound` in the axiom audit.
The conflicting-partition control kept the same vertex set and class
sizes, swapping vertices 4 and 16 in repaired leaf at token 124. Lean
rejected it: `famOK A W F 0 famRows0 = true` is false.

With #132's frozen / colour-first ordering the same control stayed at 375
nodes, with no repair. The first 4,500 nodes of each of the seven pending
representatives did emit repairs under that ordering (respectively 19,
19, 40, 26, 41, 16, 22 in order 3_10_0, 3_11_0, 4_10_0, 4_11_1,
4_11_0, 4_12_1, 5_11_1). These are prefix counts, not whole-tree
savings or new closure receipts. Leave active search jobs alone.

## Replay

From this directory, with the pinned Mathlib cache and Lean available:

```sh
export OPENBLAS_NUM_THREADS=1
export F3_MATHLIB=/absolute/path/to/pinned/mathlib
w=$(mktemp -d)
mkdir "$w/good"
python -I -O check-colour-repair.py
F3_REPAIR_COLOUR=1 python -I gen.py 15 5 9 1 "$w/good/p_15_5_9_1.json"
F3_WORK="$w/positive" F3_JOBS=2 bash check.sh "$w/good/p_15_5_9_1.json"
python -I audit.py "$w/positive" P15_5_9_1.closed
python -I -O mutate-colour-repair.py "$w/good/p_15_5_9_1.json" "$w/bad/p_15_5_9_1.json"
if F3_WORK="$w/negative" F3_BASE="$w/positive" F3_JOBS=2 \
    bash check.sh "$w/bad/p_15_5_9_1.json" > "$w/negative.log" 2>&1; then
  exit 1
fi
grep -F 'famOK A W F 0 famRows0 = true' "$w/negative.log"
grep -F 'FAILED P15_5_9_1/FamRows0' "$w/negative.log"
```

Generator controls used NumPy 2.3.5 and SciPy 1.17.0. Neither this proof
nor its speed measurements establish rank-15 profile coverage.
