# Quarter-grid trap at a nine-hit anchor

Work in a strict open interval of width `3N`, with positive selected
integer steps at most `N). If a step `f` has nine hits and the union has
at most fifteen marks, at most six marks are not divisible by `f`.
Consider two six-hit rows: one at `t = 3f/2` and one at `g` with
`f ∤ 2g`.

1. Three alternating hits of the step-`t` row are exterior and on the
   half grid (`f | 2z`).
2. If `f ∤ 4g`, no two positions in a consecutive three-hit block at
   step `g` can both be on the half grid: their difference would force
   `f | 2g` or `f | 4g`. Two blocks of three then supply at least four
   points outside the half grid, contradicting the six exterior slots.
3. Thus `f | 4g`, and every hit of the step-`g` row is on the quarter
   grid. Still, at least one hit in each consecutive pair is outside
   the half grid. The three from these pairs and the three from step
   `t` exhaust the exterior slots, all on the quarter grid.
4. Every selected step has a consecutive pair of hits, including
   the aligned two-hit exception. Taking the difference shows
   `4d/f` is an integer for every step `d`. Since `3N <= 10f`,
   `1 <= 4d/f <= 13`. Distinct steps inject into these thirteen
   indices. A sixteen-label packet therefore cannot have both kinds
   of six-hit row.

`quarter_grid_two_long_cap` checks this argument with explicit
consecutive blocks and an exterior list. The exact real-window
constructor of those block and pair inputs is not imported here.
The module checks an exact coexistence example with three labels
(`f=4,t=6,g=7`, interval `(20,59)`): 9, 6, and 6 hits, with union
size 15. Thus the packet-size conclusion matters.

The separate five-ratio exclusion of two noncommensurate six-hit rows
is **not** formalized in this module. With that exclusion, with the
eight-pure bound and its actual-window adapter, and with at most one
aligned two-hit row, `five_four_or_five_rows` gives at least five
four- or five-hit rows in a sixteen-label obstruction, or six in an
unaligned one. This is not the full Book proof.
