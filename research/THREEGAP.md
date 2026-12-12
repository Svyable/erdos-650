# Erdős #650 at length 3N — ThreeGap Lean core

Status: **Lean-certified arithmetic core only.** Written partial result
(Sven, Dec 11 2026): `f₃(m) = m` for `1 ≤ m ≤ 8`, and
`f₃(m) ≥ √(6m) − O(1)` in general, via three distinct pairs per divisor
`a < N` in the neighborhood of any Hall subset `S`, giving
`g(g−1) ≥ 6|S| − 4` for `g = |Γ(S)|`, then Hall's deficiency formula.
The full interval-to-Hall wrapper is **not** Lean-certified here; novelty
is not established; no Palomar submission.

## What is proved in `ThreeGap.lean` (core-only, Lean 4.36.0)

- `gap_label_unique`: a pair gap identifies its divisor and width, provided
  wide pairs satisfy the strict threshold `N < 2a`. Strictness is
  load-bearing: at `2a = N`, `gap 5 true = gap 10 false` (falsifier control).
- `hall_payment`: given the local pair bound `6s − 4 ≤ g(g−1)` and
  `(r−1)(r−2) < 6m − 4`, the Hall-deficiency arithmetic yields
  `r ≤ m − s + g`.
- `eight_full_hall`: for `m ≤ 8`, the local bound alone forces `s ≤ g`
  (full Hall condition), since `(m−1)(m−2) < 6m − 4` holds exactly through
  `m = 8` (`42 < 44`) and fails at `m = 9` (`56 ≮ 50`).

Axioms: `gap_label_unique` `[propext, Quot.sound]`;
`hall_payment`, `eight_full_hall`
`[propext, Classical.choice, Quot.sound]`. Zero sorry/admit/native_decide.

## What is not proved here

- Construction of the three pairs per divisor inside `(x, x+3N)` and the
  counting step `g(g−1) ≥ 6|S| − 4` (written only).
- Hall's deficiency formula application / interval-to-matching wrapper.
- `f₃(9) = 9` or an explicit eight-match obstruction — the next flip.
  This route stops at `m = 8` exactly where `hmain` fails.

## Replay

```bash
lean -DwarningAsError=true research/ThreeGap.lean   # Lean 4.36.0, exit 0
python3 research/check_threegap.py                  # PASS
python3 -O research/check_threegap.py               # PASS (explicit raises)
```

Checker: exhaustive gap uniqueness (1,281 cases), `hall_payment`
(341,431 cases), `eight_full_hall` (590 cases), plus falsifier controls
(strict threshold, dropped `hloc`) and boundary controls (`2a = N`,
`m = s = r = g = 8`, `m = 9` failure).

Note: repo toolchain is Lean/Mathlib v4.28.0 for the classical port;
this core file is standalone (no Mathlib import) and was verified on
4.36.0. It is not wired into `defaultTargets`.
