# Erdős 650 open-3N: fifteen/sixteen-label profile enumeration

Extension of the PR39 (ordered reflection / Ferrers), PR41 (aligned
slots) and PR40/42 (dense rank packet) mechanisms from fourteen labels
to fifteen and sixteen. **Scope:** this enumerates which strip profiles
a deficient open-3N window could have after those mechanisms; it does
not prove `f₃(15) = 15` or `f₃(16) = 16`, and does not address the
original open-2N Erdős problem. "Survives" means only that the named
mechanisms do not exclude the profile — never an existence claim.

## Model

Regular deficient window: `K` labels, `K-1` marks, strip profile
`(l,m,r)`, `l+m+r = K-1`, both cuts carrying `K` edges. Necessary
conditions (PR39, general geometry): rectangle `K ≤ l·m`, `K ≤ m·r`;
extreme `2K ≤ (l-1)m + m(r-1) + m + 1`; Ferrers
`K ≤ ferrers(m,r,l·m-K)` and `K ≤ ferrers(m,l,r·m-K)` where
`ferrers(m,r,d) = Σ_{j=1}^r min(m, j+d)`.

Aligned deficient window: `K` labels including the scale `N`, at most
`K-1` marks, strict-strip profile `(l,m,r)`, `l+m+r ≤ K-3`,
`s = K-1` labels below `N`. Necessary conditions: rectangle
`s ≤ l·m`, `s ≤ m·r`; PR41 slots
`s ≤ ferrers(m,r,l·m-s+1) + r + (r-1)`. The mirror slot bound is not
assumed anywhere below; checked computationally, it kills no extra
profile at `K = 15, 16`.

## Which mechanisms kill what

| layer | K=15 regular | K=16 regular | K=15 aligned | K=16 aligned |
|---|---|---|---|---|
| rectangle | 20 | 25 | 9 | 18 |
| + extreme | 20 (kills 0) | 25 (kills 0) | — | — |
| + Ferrers / slots | **17** | **22** | **7** | **15** |
| + dense packet (m=3) | **15** | **21** | — | — |

Ferrers kills, K=15: `(2,8,4)`, `(2,10,2)`, `(4,8,2)`.
Ferrers kills, K=16: `(2,8,5)`, `(2,11,2)`, `(5,8,2)`.
Slot kills, K=15: `(2,7,2)` (8 slots < 14), `(2,8,2)` (12 < 14).
Slot kills, K=16: `(2,8,2)` (10 < 15), `(2,9,2)` (14 < 15),
`(3,5,3)` (14 < 15) — note the fourteen-label aligned residual
`(3,5,3)` dies at sixteen labels by the same slot bound.

Context: Ferrers is already dying as a profile filter — it kills
5/14 at K=14, 3/20 at K=15, 3/25 at K=16, and 0/31 at K=17
(rectangle survivors all pass). Extreme kills nothing beyond
rectangle at K=15, 16.

## Surviving profiles

Regular K=15 (17; packet-killed marked †):
`(2,9,3) (3,5,6) (3,6,5) (3,7,4) (3,8,3) (3,9,2) (4,4,6) (4,5,5)
(4,6,4) (4,7,3) (5,3,6)† (5,4,5) (5,5,4) (5,6,3) (6,3,5)† (6,4,4)
(6,5,3)`. Ferrers-tight (a bound met with equality): `(2,9,3)`,
`(3,5,6)`, `(3,9,2)`, `(5,3,6)`, `(6,3,5)`, `(6,5,3)`.

Regular K=16 (22; packet-killed marked †):
`(2,9,4) (2,10,3) (3,6,6) (3,7,5) (3,8,4) (3,9,3) (3,10,2) (4,4,7)
(4,5,6) (4,6,5) (4,7,4) (4,8,3) (4,9,2) (5,4,6) (5,5,5) (5,6,4)
(5,7,3) (6,3,6)† (6,4,5) (6,5,4) (6,6,3) (7,4,4)`.
Ferrers-tight: `(4,4,7)`, `(7,4,4)`.

Aligned K=15 (7): `(2,7,3) (3,5,3) (3,5,4) (3,6,3) (3,7,2) (4,4,4)
(4,5,3)`. Tightest: `(2,7,3)` and mirror-tight `(3,7,2)` at exactly
14 slots.

Aligned K=16 (15): `(2,8,3) (3,5,4) (3,5,5) (3,6,3) (3,6,4) (3,7,3)
(3,8,2) (4,4,4) (4,4,5) (4,5,3) (4,5,4) (4,6,3) (5,3,5) (5,4,4)
(5,5,3)`.

Sub-deficient regular layers (marks `< K-1`, same bounds): K=15 with
13 marks leaves exactly the eight PR42 profiles; with 12 marks only
`(3,6,3)`. K=16 with 14 marks leaves 11 profiles; with 13 marks
`(3,6,4) (3,7,3) (4,5,4) (4,6,3)`.

## Packet layer

The dense `m=3` survivors die by the PR40/42 rank packet, in each
case because **every** accepted packet (antichain rows, pairwise
compatible, left/right counts totalling `K`) forces two distinct
first-cut edges to share a gap under the AP equations — checked
exactly over the rationals (gap-difference functional in the AP row
space), no LP needed:

- `(5,3,6)` K=15: 4 accepted packets, all containing the
  fourteen-label core `(0,5,11) (1,6,11) (0,6,12) (1,7,12)`, forcing
  gap `(0,5)` = gap `(1,7)`. **Lean:** `packet536_false`.
- `(6,3,5)` K=15: 4 accepted, all containing mirror core
  `(1,6,12) (2,7,12) (1,7,13) (2,8,13)`, forcing gap `(1,6)` =
  gap `(2,8)`. **Lean:** `packet635_false`.
- `(6,3,6)` K=16: 232 accepted, no common triple, every one with a
  forced left gap. **Computational only** (`check_profiles.py`);
  no Lean certificate here.

Control: the same code reproduces PR39/PR41 at K=14 (14→9 regular,
aligned `(2,7,2)` slot-killed, `(5,3,5)` packet: 4 accepted, all
forced).

Packet at `m=4` is **inconclusive**, not a kill: exhaustive row
search timed out (80s each) on `(4,4,6)`, `(6,4,4)`, `(5,4,5)` at
K=15 with no witness found and every accepted packet sampled
(6808 / 7873 / 1106) having a forced left gap; bounded CP-SAT
(`x ≤ 90`) returned UNKNOWN on `(3,8,3)`, `(4,4,6)`, `(5,4,5)`.
Whether the packet mechanism kills beyond `m=3` is the smallest
missing piece below.

## Lean core

`Profiles1516.lean` (core-only, no imports, Lean 4.33.1,
`-DwarningAsError`): exact enumeration theorems `regular15_exact`,
`regular16_exact`, `aligned15_exact`, `aligned16_exact` (both
directions, via exhaustive Bool checks `checkProfiles` +
`mem_of_check`/`cond_of_mem`), profile counts, and the two
fifteen-label packet theorems above. All `#print axioms` reports are
standard-only (`propext`, `Classical.choice`, `Quot.sound`); no
sorry/admit/native_decide. The geometric adapters (actual window ⇒
these hypotheses; actual `(5,3,6)`/`(6,3,5)` window ⇒ packet) are
the general PR39/PR41/PR42 theorems, not reproved here — stacking
this on those branches is the remaining formal step, so no
actual-window profile closure is claimed in this PR alone.

## Replay

```
bash research/f3-fifteen-sixteen-profiles/check.sh
```

Runs the Lean file with fatal warnings, audits axioms, and runs
`check_profiles.py` under `python3` and `python3 -O` (independent
enumeration + exact packet verification, with K=14 controls and
falsifier checks on every killed profile).

## Smallest missing / next flip

After all mechanisms: 15 regular + 7 aligned profiles at K=15,
21 regular + 15 aligned at K=16. The flip lemma is a packet
exhaustion (or witness) at `m=4` — `(4,4,6)`/`(6,4,4)` at K=15 and
`(4,4,7)`/`(7,4,4)` at K=16 are Ferrers-tight and the natural next
targets — or a genuinely new interior mechanism, since Ferrers,
extreme and slots are all but dead as filters by K=17.
