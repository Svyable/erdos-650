# Erdős 650 open-3N — per-mark one-type threaded steps ≤ 2 (arithmetic core, Lean)

**Exact label: THEOREM (Lean, core-only), arithmetic core only.**
`PerMarkThreaded.lean` formalizes Lemmas 1–4 of the written per-mark
proof (2026-12-23): in the left-edge case, no three of the four
one-type slots {A, B, C, D} through one outside mark are occupied.

- `row_ranges` — hit-count ranges for shapes (8,5), (8,6), (7,6)
  give `N ≤ 3d`, `2d < N`, `3N ≤ 7e`, `4e < 3N`.
- `same_e_pair_impossible` — Lemma 1: same-e pair D+A impossible.
- `same_d_pair_forces` — Lemma 2: same-d pair C+B forces
  `gC = gB + d` and `e = 2d`.
- `abc_impossible` — Lemma 3: A+B+C forces `d ∣ 2 * gA`, excluded.
- `cdb_impossible` — Lemma 4: C+D+B forces `3 * gB = 4 * d`,
  against `gB ≥ N/2` and `8d < 3N`.
- `abd_acd_impossible` — the two triples killed by Lemma 1.

Hypotheses are the divisibility/range facts derived in the written
proof (slot types + second hits). **Not re-proved here:** reduction
claims 1–3 (both-type ≤ 2, one-type `2g ≥ N`, slot
classification/uniqueness), the right-edge mirror, and PR #174's
pair ledger. No f₃ closure is claimed from this file alone.
Open-3N variant only; original 2N untouched. Palomar is Sven's click.

## Verification

Core Lean v4.36.0, no Mathlib imports:

```
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true PerMarkThreaded.lean
python3 check_permark.py && python3 -O check_permark.py
```

Exit 0, zero sorry/admit/native_decide; `#print axioms` for all
seven declarations: `[propext, Quot.sound]` (subset of standard
three). Checker: positive / falsifier-scan (N ≤ 120) / boundary
controls, explicit `check()`, `-O`-safe.
