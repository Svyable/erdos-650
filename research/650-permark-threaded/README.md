# Erdős 650 open-3N — per-mark one-type threaded steps ≤ 2 (Lean)

**Exact label: THEOREM (Lean, core-only), arithmetic/interface core.**
`PerMarkThreaded.lean` formalizes Lemmas 1–4 of the written per-mark
proof (2026-12-23), the reduction claims 1–3, the right-edge mirror,
and the counting composition `threaded_total_le_six`. Open-3N variant
only; original 2N untouched. Palomar is Sven's click.

- `row_ranges` — hit-count ranges for shapes (8,5), (8,6), (7,6)
  give `N ≤ 3d`, `2d < N`, `3N ≤ 7e`, `4e < 3N`.
- `same_e_pair_impossible` / `same_d_pair_forces` / `abc_impossible`
  / `cdb_impossible` — Lemmas 1–4 (same-e pair impossible; same-d
  pair forces `gC = gB + d`, `e = 2d`; A+B+C and C+D+B impossible).
- Claim 1: `both_type_k_le_three` (k ≥ 4 puts three hits strictly
  between the outside marks) and `both_type_no_three` (no three
  distinct both-type steps: same k ⇒ equal, k=1 vs k=3 ⇒ Δ<N vs Δ≥N).
- Claim 2: `one_type_large` (`N ≤ 2g` via the two-block dichotomy),
  `edge_large_left` / `edge_large_right` (`3N ≤ 4g` at an edge).
- Claim 3: `slot_classification` (A / B / left-edge C,D / right-edge
  C,D), `slot_interior_unique`, `slot_edge_unique` (≤1 step/slot).
- Left-edge triples from slot divisibilities incl. second hits:
  `left_da_impossible` (A+B+D, C+D+A), `left_abc_impossible`,
  `left_cdb_impossible`. Right-edge mirror: `right_db_impossible`
  (A+B+D, B+C+D), `right_abc_impossible`, `right_acd_impossible`.
- `threaded_total_le_six` (both ≤2 + one-type ≤2 + ≤2 ⇒ |T| ≤ 6),
  `shape_eight_close` (|S| ≤ 9+|T| ⇒ |S| < 16),
  `shape_seven_close` (|S| ≤ 8+|T| ⇒ |S| < 16).

**Interface hypotheses (explicit, not hidden):** neighbours and
second hits in the window are marks on the d- or e-lattice with the
stated row; a three-consecutive-hit block in the window forces the
other outside mark divisible by g (threaded + one-type); the
pair-ledger bounds |S| ≤ 9+|T| / 8+|T| and the count decomposition
|T| = both + one₁ + one₂. **Residual:** instantiating those
interfaces from PR #174's `TwoMarks` definitions — #174 is still a
draft stacked on `research/f3-book-eight-seam`, not on main, and its
hold is respected (not stacked on, not merged here). Until that
connection lands, no f₃ closure is claimed in Lean.

## Verification

Core Lean v4.36.0, no Mathlib imports:

```
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true PerMarkThreaded.lean
python3 check_permark.py && python3 -O check_permark.py
```

Exit 0, zero sorry/admit/native_decide; `#print axioms` for all 29
declarations: subsets of `[propext, Classical.choice, Quot.sound]`.
Checker: positive / falsifier-scan (N ≤ 120) / boundary controls,
both-type ≤2 scan (N ≤ 120), both-edges slot-set scan (N ≤ 34:
per-slot uniqueness, ≤2 occupied slots per mark), explicit
`check()`, `-O`-safe.
