# Four more fourteen-label profiles excluded by exact packet enumeration

Stacked on PR #42 (`geometry_535_false`, eight regular profiles remain).
This lane excludes four of the eight — `(5,4,4)`, `(4,4,5)`, `(5,5,3)`,
`(3,5,5)` — leaving `(3,6,4)`, `(4,6,3)`, `(3,7,3)`, `(4,5,4)` plus the
aligned `(3,5,3)` from PR #41. It does not prove `f₃(14)=14`, does not
address the original open-2N Erdős 650, and makes no priority claim.
(Uniform `f₃(m)=m` is in any case false by the seventeen-label
counterexamples in PRs #45/#47; the first failure is in `[14,17]`.)

## Reduction (unconditional, finite)

PR #42's `packet_translation` / `packet_compatible` / `packet_ap` /
`packet_left_gap_inj` are profile-independent: an actual fourteen-label /
thirteen-mark window of profile `(l,m,r)` yields antichain rank-triple
rows, pairwise compatible, left and right counts each totalling 14,
satisfying the progression equations in the ordered mark values, with
distinct first-cut gaps (and, symmetrically, distinct second-cut gaps).

`check_packet_profiles.py` enumerates **every** such packet for the four
profiles and verifies in exact integer arithmetic (Bareiss fraction-free
elimination over ℚ; a mod-prime search only locates the collision pair)
that every accepted packet's progression equations force two distinct
first-cut gaps, or two distinct second-cut gaps, to be equal:

| profile | rows per middle rank | accepted packets | exact-verified collisions |
|---|---|---|---|
| (5,4,4) | 456, 381, 382, 462 | 14,776 | 14,776 |
| (4,4,5) | 462, 382, 381, 456 | 14,776 | 14,776 |
| (5,5,3) | 288, 221, 184, 175, 192 | 83,391 | 83,391 |
| (3,5,5) | 192, 175, 184, 221, 288 | 83,391 | 83,391 |

Controls: `(5,3,5)` positive control passes (4 accepted packets, PR
#42's profile); at totals 8 an unforced packet exists (boundary
falsifier), and the exact collision test rejects empty/single-triple
packets while verifying the `(5,3,5)` core collision. Explicit checks
only, safe under `python3 -O`.

## Lean scope

`CollisionSoundness.lean` (core Lean only, no Mathlib) certifies the
linear-algebra soundness step: an integer-weighted sum of progression
residuals vanishes under the progression equations, so a verified
combination equal to a gap difference forces the gaps equal. The finite
enumeration is **computational, not yet a Lean `decide`** — that is the
exact residual for a PURE label, together with the adapter from
`packet_translation` rows to this checker's row enumeration (the
generalisation of PR #42's `mem_genRow` beyond the `(5,3,5)` constants).

## Next attack

`(4,5,4)`, `(3,6,4)`, `(4,6,3)`, `(3,7,3)`: packet enumeration does not
close these at the same cost (the `(4,5,4)` packet count is far larger,
and a geometry-level SMT search that refutes the four profiles above in
seconds does not refute `(4,5,4)`/`(3,7,3)`), so they likely need actual
window arithmetic beyond the packet/geometry relaxation, or a smarter
certificate (dominance layers as in the thirteen-label closure).
Aligned `(3,5,3)` remains separate (PR #41 slot bound gives 19 ≥ 13).
