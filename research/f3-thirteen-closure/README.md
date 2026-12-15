# Thirteen-label closure for the open-3N Erdős 650 variant

Stacked on #35 (`research/f3-balanced-closure`, balanced `(4,4,4)` closed)
merged with #36 (`research/f3-middle-six-dominance-dec13`, `(3,6,3)` closed
by dominated-frontier certificate, stacked on #34's local certificates and
rank packets), both on #32 (aligned windows and the four-profile
`RegularResidual`).

This lane discharges `RegularResidual` and proves

```lean
theorem Erdos650ThirteenClosure.f3_thirteen : Erdos650Three.f3 13 = 13
theorem Erdos650ThirteenClosure.f3_eq_of_le_thirteen (m : Nat) (hm : m ≤ 13) :
    Erdos650Three.f3 m = m
```

for the open-3N variant only.  The original open-2N Erdős 650 problem
(solved by van Doorn–Li–Tang) is not addressed.  No priority claim is made;
prior-art audit is separate.

## Method

`ClosureSearch.lean` (core Lean only) is a dominated-frontier covering
search over rank rows for `(3,5,4)`, in the style of #36.  A covering
state has exact left/right edge counts, a frontier coordinatewise below
the actual prefix frontier, and a compressed certificate mask contained
in the actual prefix mask.  `generate.py` validates the 116 local
reflection witnesses of #34 exactly, greedily selects a subset covering
all 7,987 exact-count `(3,5,4)` leaves, and computes covering layers by
pruning dominated successors.  Completeness (`advance_soundD`,
`false_of_checkSteps`) is proved against `actual_unbalanced_packet`:
every genuine geometry is covered at every layer unless a certificate
pattern is present, and certificate patterns are impossible by the local
reflection identities (equal coordinates or equal gaps).
The `(4,5,3)` profile is reduced to `(3,5,4)` by `reverse_geometry`;
`(3,6,3)` is #36's `middle_six_geometry_impossible`; `(4,4,4)` is #35's
`balanced_thirteen_window`.

The finite checks are certified by ordinary kernel reduction only:
generated layer checks are split into bounded chunks verified with
`decide +kernel` in separate processes.  No `native_decide`, no
compiled-evaluation claim, no custom axioms.

## Reproduce

With Lean 4.33.1 and Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474` (with cache) available:

```sh
F3_MATHLIB=/path/to/pinned/mathlib bash research/f3-thirteen-closure/check.sh
python3 research/f3-thirteen-closure/replay.py
python3 -O research/f3-thirteen-closure/replay.py
```

Residual: `f₃(14)` and beyond; the uniformity question for the 3N variant
remains open.
