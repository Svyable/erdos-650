# One short anchor, and the third row next to a 13-mark pair

**Verdict: EXACT WALL.** This lane builds on Sven Hardy Benson's
upper/lower-bound pincer for the exact open-3N variant (Book notes on
`research/f3-book-quarter-anchor`, commits 8be2238 and 1333667). It does not
change the kernel-checked first failure at 17 (#135), retires no donor yet,
and nothing here is a submission.

Window `(x, x+3N)`, `x ≥ 1`, `N` a positive integer; a label `f ≤ N` owns every
multiple of `f` in the window. A family of `q ≤ 16` labels is deficient when its
`m` marks satisfy `m < q`.

## 1. What was checked, from his branch

- **SHORT-STEP.md (8be2238): correct.** Every case of the ledger re-derived by
  hand: `on ≥ 10` from the span, `c ≤ ⌊2(on+1)/3⌋`, the on=10/off=5 case
  through the odd slots `3d/2` (six hits, three marks at residue `d/2`) and
  `5d/2` (four hits, two). CI run 50634306729 green.
- **TWO-ANCHOR.md (1333667): correct.** Steps 1 to 4 re-derived. One reading
  note: in step 3 the span bound `(h−1)f ≥ 3N/2` needs `f ≥ 3N/4` when `h = 3`
  (true, from `4f ≥ 3N`), not only `f ≥ 3N/5`. CI run 50634682270 green.
- **(6,4,6) versus (4,7,4): two different objects.** (6,4,6) is the 17-label,
  16-mark witness of #45 (every label a pure triple). (4,7,4) is the band
  profile of the hardest 16-label, 15-mark case to exclude; the four-corner
  argument is an exclusion of pure rows there (at most 13 extractable triples,
  so at least three labels repeat in the middle band), not a witness.

## 2. A single short anchor (new, Lean core green)

Let the one step below `N/3` be `d ∈ [3N/10, N/3]` (SHORT-STEP plus the
two-eight-hit lemma leave at most one). Run the SHORT-STEP ledger with it.

- The anchor has 8, 9 or 10 hits, and 8 only when `3d = N`
  (`anchor_hit_range`).
- Slots `k = 2f/d` lie in `{2, …, 6}` (slot 1 is a step below 3N/10), so at most
  five commensurate labels (`anchor_slots`).
- Off-lattice marks `off ≤ 4` close for every hit count. At 10 hits and
  `off = 5`, the slot `3d/2` has at least five hits (`odd_slot_three_hits`),
  so two odd-indexed hits share residue `d/2` and void a pair; without that
  slot only four commensurate labels remain. Either way `q ≤ 15`.

`single_anchor_residual`: only **9 hits (or 8 with `3d = N`) and at least five
off marks** survive. With TWO-ANCHOR this tightens further: every other row has
at most 4 off hits (5 when `3d = N`), hence at most 7 hits, and a row with 4 off
hits makes a 13-mark pair, which by §3 forces `off = 6`.

## 3. The third row next to a 13-mark pair (new, Lean ledger in CI)

Take two rows covering exactly 13 marks. Call a third row *bi-noncommensurate*
if neither row's step divides twice its step.

1. **At most nine commensurate labels, not ten.** A row with step below `3N/8`
   has at least eight hits, and two-eight-hit allows only one such row. It has
   at most five slots. The other row has step at least `3N/8`, so slots
   `k ≤ 16/3`: four (`light_slots`), or three when its half-step is a label
   (`wide_slots`).
2. **No exterior mark (`m = 13`).** TWO-ANCHOR step 2 needs an exterior mark in
   every three consecutive hits, so every bi-noncommensurate row has at most
   two hits and is the single `f = N` row. Then `q ≤ 9 + 1 = 10 < 14`.
3. **One exterior mark (`m = 14`).** TWO-ANCHOR steps 2 and 3 apply verbatim
   to any two rows with steps at least `3N/10`: at most four
   bi-noncommensurate rows. Then `q ≤ 9 + 4 + 1 = 14 < 15`.

`thirteen_pair_full`: **a 13-mark pair forces `m = 15`, `q = 16`, with exactly
two exterior marks.** (The same nine-slot count also tightens TWO-ANCHOR's own
ledger from 10 to 9.)

## 4. The first missing implication

> In a deficient family with 15 marks and 16 labels, all steps at least
> `3N/10`, containing two rows that cover 13 marks, there are at most five
> bi-noncommensurate rows (at most six when both rows have at most seven hits).

Each such row has every three consecutive hits meeting the two exterior marks
`y₁, y₂`, so it has at most eight hits. Rows through exactly one `yᵢ` obey the
`m = 14` analysis (at most two residue slots per row and per `yᵢ`, at most
eight in all); rows through both have step `(y₂ − y₁)/j` for some `j ≤ 9`. The
crude total is therefore too large: closing this needs the two exterior marks
to interact, for example through the four-hit rows having `yᵢ` interior (so
both `yᵢ ± f` are on a row lattice), not a sharper pair bound. If **no** pair
covers 13 marks, the regime is separate: all pairs cover at most 12.

How this maps onto the #144 wall: an anchor (step at most `N/3`, at least eight
hits) is a long label, so §2 is the heavy corner of long-label exclusion. The
no-anchor regime is the rest of it: all steps above `N/3`, pure rows handled by
the written pure-three theorem, long rows still open.

## 5. Solver map (external z3, not proofs)

PR51 full-menu model with SHORT-STEP added as a hypothesis (every selected step
at least `3/10` after normalizing `N = 1`). `anchor.py` needs
`research/f3-book-dichotomy` from #144 and `libz3.so.4`.

- Single-anchor regime (some step at most `1/3`): 53 of the 56 profiles with
  15 or 16 labels unsat within 120 s; (16,6,6,3,0) and (16,5,7,3,0) unsat in
  301 s and 342 s; (16,6,5,4,0) still running when this was written.
- SHORT-STEP alone does not make the hard profile easy: (16,4,7,4,0) takes 154 s
  (275 s without it), (16,4,7,4,1) 3 s. No-anchor regime on (16,4,7,4,0): 128 s.

## 6. Size budget for Palomar

Compressed preserved-source artifacts (`source-donor-*`, 2026-12-20), 26 donors,
578.9 MiB in all (`source-lower-workspace` is another 39.5 MiB):

| Donor | Band profile | MiB | Share |
| --- | --- | ---: | ---: |
| `P15_4_11_0` | (4,7,4) loose | 158.8 | 27.4% |
| `P15_4_11_1` | (4,7,4) strict | 130.8 | 22.6% |
| `P15_4_10_0` | (4,6,5) loose, mirror (5,6,4) | 70.8 | 12.2% |
| `P15_4_12_1` | (4,8,3) strict | 67.9 | 11.7% |
| `P15_5_11_1` | (5,6,4) strict | 55.2 | 9.5% |
| other 21 | | 95.3 | 16.5% |

Assuming the 1,406 MiB checkout scales with these shares (an estimate, since
compression ratios differ), retiring the first three leaves about 590 MiB, and
the first four about 430 MiB. So getting below 500 MiB by donor removal needs
both (4,7,4) donors plus (4,6,5) loose and (4,8,3) strict. No lemma here retires
a whole profile: every piece is a lemma about families, and it removes donors
only once the full lower bound is proved, at which point all 26 go.

## Replay

    lean -DwarningAsError=true research/f3-book-anchor/SingleAnchor.lean   # Lean 4.33.1, no Mathlib
    python3 research/f3-book-anchor/anchor.py 16 4 7 4 0 anchor 120000

CI: `.github/workflows/f3-single-anchor.yml` (warning-fatal, audits the eight
declarations, standard axioms only).
