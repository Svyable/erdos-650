# Symmetrized two-cut encoding for the 14–16 first-failure hunt

**Label: computational relaxation + Lean arithmetic core. This does not
prove `f3(14)=14`, `f3(15)=15`, or `f3(16)=16`. No Palomar, upstream,
novelty, or priority claim.**

## Verdict

The fastest remaining gap is not another profile filter: it is the six
sixteen-label first-failure representatives left `unknown` by PR #59 —
regular `(4,6,5)` flags `00`, `(5,5,5)` flags `00`, `(4,7,4)` flags
`00`/`01`, aligned `(4,8,3)`, aligned `(5,6,4)` — plus a kernel-checked
certificate for whatever excludes them. This packet builds the strongest
rank relaxation we have for exactly those cases (both cuts as full
progression families, not one cut plus transport), validates it against
the genuine 17-label witness, and records honestly that all six remain
`unknown` at the timeouts below. Determining 14/15/16 now hinges on
certificate extraction or one more valid constraint family, not on
rescaling profile filters (PR #46 leapfrog audit: histogram/Ferrers
mechanisms die in the interior; row incidences are retained here).

Context: `f3(13)=13` PURE kernel (PR #37, head `4f9fce3`), every
`m ≥ 17` fails (PR #45, merged), dilation/padding downward implication
(PR #52, merged: `f3(16)=16` would give every smaller `f3(m)=m`),
aligned `(3,5,3)` the remaining aligned 14-case, `(5,3,5)` closed
(PR #40/#42), `(2,7,2)` aligned slots (PR #41), pure-three threshold 17
(PR #48, merged), mixed-middle anchor sieve (PR #55/#58), first-failure
sliding barriers and corrected reversal (PR #59). First failure
`m* ∈ [14,17]`; `m* = 17` iff first failure at 14, 15, 16 is excluded.

## The encoding (`scan.py`)

Normalized marks `0 < z_0 < … < z_{q-2} < 3`, bands `(0,1]`, `(1,2]`,
`(2,3)` of sizes `(l,m,r)`, boundary flags for marks exactly at `1`, `2`.
Two edge families, each with full progression/owner semantics:

- **First cut** `p`: `q` edges `L×M`, distinct gaps `a/N`, progression
  points forced to exit `(0,3)` or land on a rank (rank-distance
  candidate sets as in PR #51), owner booleans exact.
- **Second cut** `t`: `q` edges `M×R` (`q-1` aligned: the `a=N` label
  has marks only at `1,2`), same progression/owner semantics — this is
  the symmetrization PR #51/#59 lacked (they transported gaps only).
- **Linking:** every selected `p`-gap occurs as a selected `t`-gap and
  conversely (distinctness makes the gap multisets equal); owner counts
  per mark agree between families (aligned shift `+1` at the anchors).
- **Band incidence (new):** every label meets every band (aligned label
  exempt in `R`), per-label and summed (`≥ q` incidences per band,
  `≥ q-1` in `R` aligned); some mark in each band has at least
  `ceil(q/band)` owners.
- **Menu/mixed:** every label has `≥ 3` marks (aligned anchor `≥ 2`);
  for `q ≤ 16`, some label is mixed-middle (`z_j + gap ≤ 2`, the PR #48
  pure-three residual) and owner sum `≥ 3q+1`. `q = 17` is exempt —
  the genuine witness is pure-three.
- **First-failure package (PR #59 mechanisms, retained):** anchor gap
  `= 1` after shrinking `N` to `max A` (same-origin subwindow; first
  failure forces no marks lost), dual-owner cuts `|owners(T)| ≥ |T|+1`
  for `|T| = 2`, sliding spans (at most `j-1` gaps with `3·gap ≤ span`
  over any `j+1` consecutive extended marks, `2 ≤ j < q`).

Validity sketch: an actual first-failure window supplies both cut
families (consecutive multiples straddling each cut; distinct labels give
distinct gaps), exact owners, band incidence (spacing `a ≤ N` meets each
half-open band; only the aligned `a=N∣k` label misses `R`), and the
first-failure constraints by minimality (dual: a mark set with `≤ |T|`
owners leaves a deficient proper subfamily; sliding: `j` labels with
`3a ≤ span` see `≤ j-1` marks in the contained length-`3a_max`
subwindow, against `Good j j`). So UNSAT excludes that profile/flags as
a first failure — modulo this written argument and the PR #37/#48/#51/#59
adapters, none of which is composed into a Lean theorem here. SAT would
not lift automatically (cross-label congruence is forgotten).

## Evidence (external solver receipts, not kernel certificates)

- **Positive control:** Lemm 17/16 witness (`N=1811`, PR #47 marks)
  satisfies the full encoding: `CONTROL17 sat`; mutating one mark by
  `1/1811` gives `unsat` (`replay.py`, both Python modes).
- **Whole-profile UNSAT corroboration at 15** (no reflection needed):
  `(3,9,2)` and `(6,4,4)` regular, symmetrized encoding without the
  first-failure package, `unsat` in ~104s/~101s at 180s timeout
  (system libz3, 4-way parallel). PR #59 already covers all 23
  fifteen-label profiles computationally; these are independent-encoding
  receipts for two of its reflection-dependent cases.
- **Fourteen:** `(5,3,5)` regular `unsat` in ~27s (60s timeout),
  consistent with PR #42's packet closure.
- **Sixteen, the six unresolved representatives:** all `unknown` —
  symmetrized encoding at 240s (4-way parallel) for the four regular
  cases; aligned cases and dual-degree-3 / no-sliding / seed variants at
  90s; Z3 5.5 (logic `ALL`) and cvc5 1.5 (sum-of-ite pseudo-Booleans)
  at 90s on `(5,5,5)`, `(4,6,5)`, `(4,7,4)` flags `00`, aligned
  `(4,8,3)`. No SAT witness at 14–16 in any run. `unknown` is not an
  exclusion.
- **Lean core** (`SymmetrizedCore.lean`, core-only, Lean 4.33.1
  `-DwarningAsError` exit 0): band-incidence and owner-sum counting,
  dual-owner and sliding arithmetic, mixed owner sum, reflection
  involution, six-case shape (`decide`), threshold arithmetic.
  Axioms: standard three only (`propext`, `Classical.choice`,
  `Quot.sound`); `unresolved16_shape` depends on none. No
  `sorry`/`admit`/`native_decide`.
- **Checker** (`replay.py`, `python3` and `python3 -O`): reflection
  audit (33 filtered 16-profiles, 99 flag cases, six unresolved in
  distinct classes), encoding-structure and load-bearing-block checks,
  wrong-profile falsifier, `q=17` mixed-exemption boundary, control and
  mutated-witness falsifier.

## Priority audit

Original Erdős #650 is the length-`2N` problem, solved by van Doorn,
Li and Tang (arXiv:2603.28636, `f(m)=min(m,ceil(2√m))`, also `2≤c<3`);
at `c=3` Erdős recorded only a `√(6m)`-scale bound and "all hell breaks
loose". The open-`3N` threshold `m*` and the values `f3(14..16)` are, to
our knowledge, not in the literature; the 17-label witness descends from
Lemm's sums-differences support (arXiv:1404.3745) via PR #47, and the
CRT/progression-kit transfer is Green–Ruzsa. No novelty is claimed for
the encoding, the sliding/dual mechanisms (PR #59), or any UNSAT receipt.

## Residual / next flip

Residual is exactly: six 16-label representatives `unknown` in every
relaxation tried, and no kernel certificate for any SMT exclusion.
Next flip, in order: (1) proof-producing run + independently checked
certificate (Boolean resolution over exact linear inequalities) for one
resolved case, then the six; (2) a congruence-aware constraint family
(labels/marks share denominator `N`, `a_i ∣ mark`) or packet/dominance
certificates for `(5,5,5)` flags `00`; (3) cube-and-conquer over
anchor-edge position with the lighter PR #59 encoding. Any one of these
closing the six determines `m* = 17` computationally; Lean composition
through PR #37/#48/#51/#59 adapters is still required for PURE.

## Replay

```bash
python3 research/f3-sixteen-symmetrized/replay.py
python3 -O research/f3-sixteen-symmetrized/replay.py
python3 research/f3-sixteen-symmetrized/scan.py --control
python3 research/f3-sixteen-symmetrized/scan.py 16 5 5 5 0 --flags 0 0 --timeout 90000
elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true \
  research/f3-sixteen-symmetrized/SymmetrizedCore.lean
```
