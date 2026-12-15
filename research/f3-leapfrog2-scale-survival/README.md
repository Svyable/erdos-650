# Erdős 650 open-3N leapfrog² — scale-survival audit

Scope: arithmetic audit of the exclusion mechanisms named in PR37
(`f3(13)=13`, head `4f9fce3`, provisional), PR39 (Ferrers/reflection),
PR40 (actual regular `(5,3,5)` dense packet), PR41 (aligned `(2,7,2)`).
PR text read via `gh api` plain text only; no repo clone/build/checkout.
"Escape" below means only that the named counting bound does not exclude
the profile — never an existence claim for a window. Nothing here proves
`f3(14)` or addresses the original open-2N Erdős 650.

## Model and hypothesis boundaries

Strips `L, M, R` have mark counts `l, m, r`; `s` = labels below `N`;
`|E| = |F| = s`; deficit `D = l*m - s` (so `s ≤ l*m`); profile size
`s ≤ l + m + r + c` with `c = 0` in the regular fourteen-label case
(`l+m+r = s = 13`) and `c = 2` in the aligned case (`l+m+r = 11`, `s = 13`).

- Regular exclusion (PR39): `ferrers(m,r,D) < s`, where
  `ferrers(m,r,D) = Σ_{j=1}^r min(m, j+D)`.
- Aligned exclusion (PR41): `slotsBound(m,r,D) < s`, where
  `slotsBound(m,r,D) = ferrers(m,r,D+1) + 2r - 1`.
- The regular bound must **not** be applied to aligned windows:
  `ferrers(7,2,1) = 5` and `ferrers(5,3,2) = 12` are both `< 13`, yet
  `(2,7,2)` needs PR41's weaker slot argument (10 slots) and `(3,5,3)`
  survives (19 slots). This is the PR39/PR41 hypothesis boundary.
- Ferrers alone does not exclude regular `(5,3,5)`:
  `ferrers(3,5,2) = 15 ≥ 13`. PR40's dense packet is load-bearing there.

## Two corrections to the task's stated claims

1. **"Exclusion requires bounded `r` and bounded `D`" is false.**
   Cap-cone counterexample at every `t ≥ 4`: `l = m = t`, `r = 2`,
   `s = 2t+2`, `D = t²-(2t+2) ≥ t`, yet `ferrers = 2t < s`.
   Even `r` need not be bounded: `l = t²`, `m = r = t`, `s = t²+2t`
   gives `ferrers = t² < s` with `r, D → ∞`. What is true is the
   dichotomy below.
2. **"`D` bounded + `l+m ≤ s` forces `min(l,m)` bounded" is false.**
   Counterexample family `l = m = t`, `s = t²`: `D = 0`, `l+m ≤ s`,
   `min(l,m) = t`. The correct hypothesis is the *upper* bound
   `s ≤ l+m+r+c`, which yields `(l-1)(m-1) ≤ r+c+D+1`.

## (a) Ferrers/reflection: exact classification

Sandwich (Lean: `ferrers_le_cap`, `ferrers_two_le_uncapped`,
`ferrers_ge_r_min`):

```
r·min(m, D+1) ≤ ferrers(m,r,D) ≤ min( r·m ,  r·D + r(r+1)/2 )
```

Exact piecewise form, with `k = clamp(m-D-1, 0, r)` uncapped terms:
`ferrers = k·D + k(k+1)/2 + (r-k)·m`. Endpoint regimes are exact in Lean
(`ferrers_eq_cap_of_le`: `m ≤ D+1 ⇒ ferrers = r·m`;
`ferrers_eq_uncapped_of_le`: `D+r ≤ m ⇒ 2·ferrers = 2rD + r(r+1)`).

- **Necessary** (`exclusion_necessary`): exclusion implies
  `r·min(m, D+1) < l+m+r+c`. So either `r·m` is below profile size
  (capped/left-heavy cone) or `r·(D+1)` is (small-deficit regime).
  The sandwich is not exact at the boundary: regular `(2,9,2)` has
  necessary quantity `12 < 13` but `ferrers = 13 = s` (escape).
- **Sufficient, survives all scales** (`cap_exclusion_survives`):
  `r·m < s`, i.e. under `s = l+m+r+c`, `l > (r-1)m - r - c`
  (left-heavy cone; mirror statement with `D' = r·m - s` gives the
  right-heavy cone). Also `r ≤ 1` excludes at every `m`
  (`r_one_ferrers_exclusion`), though `s ≤ r·m` already kills `r = 1`.
- **Bounded regime dies** (`bounded_deficit_product/min/middle_bounded`):
  `s ≤ l+m+r+c`, `l·m = s+D`, `r ≤ R`, `D ≤ B` give
  `(l-1)(m-1) ≤ R+c+B+1` and `min(l,m) ≤ R+c+B+2`; with `l ≥ 2`,
  `m ≤ R+c+B+2`. So bounded-`r`, bounded-`D` exclusion is a
  finite-window mechanism: empty as `m → ∞`.
- **Fixed endpoints die** (`fixed_endpoints_escape_regular`): fixed
  `l ≥ 2`, `r ≥ 2`, escape once `m ≥ 3(l+r+c)` (clean sufficient
  threshold, not sharp).

Sharp family thresholds (regular, `s = l+m+r`):

| family | `s`, `D` | ferrers | excluded | escape |
|---|---|---|---|---|
| `(2,t,2)` | `t+4`, `t-4` | `2t-5` | `4 ≤ t ≤ 8` | `t ≥ 9` |
| `(3,t,3)` | `t+6`, `2t-6` | — | `t = 3` (6<9) | `t ≥ 4` |
| `(t,t,t)` | `3t`, `t²-3t` | `t²` for `t≥4` | `t = 3` (6<9) | `t ≥ 4` |

## (b) Saturation `m ≤ r` (`r ≥ 3`, saturated cuts)

Survives only as a **cone exclusion**: saturated cuts force `m ≤ r`, so
fixed `r` bounds `m` (`saturation_middle_bounded`); as `m → ∞` it forces
`r ≥ m` (right-heavy/balanced), it does not exclude large `m` itself
(`saturation_escape_family`: `m = r = t` satisfies it at every scale).
Escape routes: `r ≥ m`, unsaturated cuts, or `r < 3` (hypothesis absent —
e.g. aligned `(3,5,3)` has `m=5 > r=3` and is untouched by this mechanism).
Note `(5,3,5)` satisfies `m ≤ r`, so saturation alone never excluded it.

## (c) Gap-injectivity / AP dense packet (bounded middle)

Survives exactly in its hypothesis regime: **bounded `m`**. The `(5,3,5)`
packet (`m = 3`, four leaves, common 4-AP witness, PR40 transport) is a
finite certificate whose size depends on the middle-strip bound `M`; for
each fixed `M` such a packet can in principle be rebuilt, but no fixed
packet excludes `m > M` (`bounded_middle_hypothesis_dies`), and certificate
size grows with `M`, so this is not a uniform `m → ∞` mechanism.
Abstract capacity form (schema, not PR40's exact constants): if exclusion
is "packet count `l` exceeds capacity `κ(m) = m+K`", it survives while
`m ≤ M` and `l > M+K` (`gap_capacity_survives_bounded_middle`) and dies
for fixed `l` once `m ≥ l` (`gap_capacity_dies_fixed_l`). Density reading:
with `l, r` fixed and `m → ∞` the packet is no longer dense (`l/m → 0`);
with all strips growing, a uniform AP conclusion would need a
Szemerédi-type input, not a finite packet. **Verdict: finite-window /
bounded-middle mechanism; dies as a uniform scale argument.**

## (d) Aligned slot argument: when it dies

`slotsBound(m,r,D) = ferrers(m,r,D+1) + 2r - 1`.
Necessary: `r·min(m, D+2) + 2r - 1 < s` (`aligned_exclusion_necessary`).
Survives all scales only in the aligned cap cone
`r·m + 2r - 1 < s` (`aligned_cap_exclusion`, left-heavy) and at `r = 1`
(`r_one_slots_exclusion`). Fixed `l ≥ 2`, `r ≥ 2`: escape once
`m ≥ 3(l+r+c)` (`fixed_endpoints_escape_aligned`).

Sharp aligned thresholds (`s = l+m+r+2`):

| family | `s`, `D` | slotsBound | excluded | escape |
|---|---|---|---|---|
| `(2,t,2)`, valid `t ≥ 6` | `t+6`, `t-6` | `2t-4` | `6 ≤ t ≤ 9` | **`t ≥ 10` (dies)** |
| `(3,t,3)`, valid `t ≥ 4` | `t+8`, `2t-8` | — | never | all valid `t` |
| `(t,t,t)`, valid `t ≥ 4` | `3t+2`, `t²-3t-2` | `≥ t²` | never | all valid `t` |

PR41's "every scale" is origin/scale of the window at the fixed profile
`(2,7,2)` (10 slots < 13 labels); it is **not** the family `(2,t,2)` as
`t = m → ∞`, where the same formula dies at `t = 10` (16 slots = 16 labels).
`(3,5,3)`: 19 slots ≥ 13, and aligned `(3,t,3)` never excludes — the
fourteen-label residual is exactly where this mechanism is already dead.

## Audit table

| mechanism | survives `m→∞`? | exact survival region | death / escape |
|---|---|---|---|
| Ferrers uncapped `rD+r(r+1)/2` | No (alone) | bounded `r,D` ⇒ `m ≤ R+c+B+2` | fixed `l,r ≥ 2`: escape `m ≥ 3(l+r+c)` |
| Ferrers cap `r·m` | **Yes, cone** | `r·m < s` (left-heavy; mirror right-heavy) | balanced/fixed endpoints escape |
| Ferrers `r ≤ 1` | Yes (degenerate) | `m < s` | — (already killed by `s ≤ rm`) |
| Saturation `m ≤ r` | Cone only | saturated, `r ≥ 3`, fixed `r` bounds `m` | escape `r ≥ m`, unsaturated, `r < 3` |
| Gap/AP dense packet | No (uniform) | bounded middle `m ≤ M`, packet `> κ(M)` | fixed packet dies `m > M`; needs uniform AP input |
| Aligned slots | Cone only | `rm+2r-1 < s`; `r=1` | `(2,t,2)` dies `t=10`; `(3,t,3)` never excludes |

**Bottom line:** every current exclusion is either finite-window
(bounded deficit, dense packet, dominated-frontier certificates) or a
cone condition (cap left/right-heavy, saturation right-heavy). The
balanced/fixed-endpoint interior — `(3,t,3)`, `(t,t,t)`, and already
`(3,5,3)` at fourteen — escapes all of them. A leapfrog² step needs a
uniform mechanism in that interior (e.g. translate-covering +
divisibility), not a rescaling of PR39–PR41.

## Verification

- `ScaleSurvivalAudit.lean` — Lean core only, no imports, no
  sorry/admit/native_decide; `lean -DwarningAsError=true` exit 0 on
  Lean 4.33.1; `#print axioms` for 26 named theorems: standard only
  (`propext`, `Classical.choice`, `Quot.sound`; most need only
  `propext`/`Quot.sound`, saturation none).
- `check_scale_survival_audit.py` — independent recomputation;
  `CHECKER_PASS` under both `python3` and `python3 -O`; includes
  boundary falsifiers (mutated thresholds at `t = 8/9/10`, `(3,5,3)`,
  `(5,3,5)`, and both corrected claims) that must be false.

## Pre-existing files in this directory (not mine, untouched, do not land)

`NOTES.md` and `ScaleSurvival.lean` were already present. They contain
the two false claims corrected above, and `thin_escape` there asserts
aligned `(2,t,2)` escape from `t ≥ 8`; in fact slots at `t = 8, 9` are
`12 < 14` and `14 < 15` (still excluded), escape starts at `t = 10`.
