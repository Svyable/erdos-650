# 16-label short-circuit experiment

Generator-only switches: `F3_COLOUR_FIRST=1` runs the existing verified
colour-leaf test before building rows and calling the LP solver.
`F3_PROJECT_GAPS=1` computes an exact rational quotient by the homogeneous row
equalities. One normal form per selected step replaces a rank test per pair.
A collision reconstructs and checks the existing integer equal-step witness
before exporting it. No new Lean leaf format or trusted assumptions.

Controls used frozen colour order, exact core and primal reuse, one BLAS thread,
Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 for replay.

| Profile | Nodes, before/after | Primal LP calls, before/after |
| --- | ---: | ---: |
| P15_2_11_0 | 2101 / 2101 | 690 / 302 |
| P15_4_8_0 | 703 / 703 | 284 / 260 |

These are reductions in solver calls, not tree-size reductions. Exact projection
and numeric gap discovery produced the same node and LP counts on these
controls; no general speed claim or full-rank closure is made. The default
search order stays unchanged. For sparse live sets, iteration uses the same
colour order without scanning all vertices; the two test certificates were
unchanged byte-for-byte by that change.

`python3 -I -O check-gap.py` passed 2,052 span controls and 2,048 shadow
controls including independent-coordinate mutations. An equality witness is
still reconstructed from the packet rows; numerical feasibility never
discharges a leaf.

`replay/p_15_2_11_0.json.gz` holds the 2,101-node output (raw SHA-256
`6e3c94076ac3a46a82364e37ab8ad61b7c91934445013b6e5956a804b9cd5573`).
The priority replay workflow checks the archived `P15_6_11_1` input on the
exact PR head. It is a one-profile check, not the manual full-rank fan-out.

## Opposite shadows, a second short circuit

`F3_PROJECT_SIGNS=1` also looks for two inequality rows whose shadows
cancel with nonnegative weights and a positive right-hand side (or one such
row whose shadow is zero). Recover the equality-row combination, clear
denominators, and verify the resulting Farkas vector using the existing
integer checker. This shortcut can fire before either LP. Transport of an
unverified numerical result is not involved.

| Profile | Colour first only | With opposite shadows | Tree nodes (both) |
| --- | ---: | ---: | ---: |
| P15_2_11_0 | 302 LP calls | 128 | 2,101 |
| P15_2_12_0 | 110 LP calls | 53 | 1,501 |
| P15_4_8_0 | 260 LP calls | 188 | 703 |
| P15_3_13_1 | 3,880 LP calls | 1,474 | 29,117 |

`python3 -I -O check-sign-shadow.py` passed nine exact controls:
including one-coordinate perturbation, zero right-hand side, proportional
same-sign shadows, and a nonhomogeneous equality. This is an opt-in
generator heuristic, not a new trusted Lean rule. On the small control
P15_2_11_0, colour-first nearly doubled the raw token size; a smaller LP-call
count is not evidence that kernel replay got faster. The optional
`F3_COLOUR_FIRST_MAX_VERTICES` caps the size of an early colour leaf without
removing the normal late colour check; 128 shipped about 364 KiB there
instead of 388 KiB and used 350 instead of 302 LP calls in the separate cap
probe. No cap is presumed universally best.

### Archived exact inputs

| Input | Nodes | SHA-256 (uncompressed JSON) | Status |
| --- | ---: | --- | --- |
| `p_15_2_11_0.json.gz` | 2,101 | `6e3c94076ac3a46a82364e37ab8ad61b7c91934445013b6e5956a804b9cd5573` | Lean All and axiom audit passed |
| `p_15_2_12_0.json.gz` | 1,501 | `7944f68cd6b14ba265d914dda8aea4761e5338508542cc5834726021fe1de879` | Lean All and axiom audit passed |
| `p_15_2_13_0.json.gz` | 119 | `ca200dbb014dc2f43276fece5868e8d1c1573c91da8bf5941dd1dcee87d0f1fc` | Lean All and axiom audit passed |
| `p_15_3_13_1.json.gz` | 29,117 | `b1b44cc811590f3c01d1aa667ca97d802bc7e55bc5c3f658da537adac4c54602` | Lean All and axiom audit passed with family reuse |

The P15_2_11_0 input is the colour-first + quotient-step variant, not the
opposite-sign variant. Warning-fatal replay through `All` returned
`AXIOM_AUDIT_PASS 8 required, 32 audited, standard axioms only` with
`TABLE_ROWS=24 F3_FAMILY_ROWS=128 CH=350 G=4 F3_JOBS=2`. P15_2_13_0
uses only colour and count leaves. All these claims stop at specific
profiles; full rank-15 coverage and the 3N threshold theorem remain open.

The two named direct certificates, `P15_2_11_0.closed` and
`P15_2_13_0.closed`, each use only `propext`, `Classical.choice`,
and `Quot.sound`. The separate `replay/P15_4_13_0.lean` mirror theorem
compiled against the first on the same toolchain with those same axioms.
An opposite-shadow-generated replay of the already checked P15_4_8_0 also
passed All and the 8-required/32-audited check. No whole-rank claim.

Follow-up: opposite-sign candidate P15_2_12_0 passed All and the 8-required,
32-audited standard-axiom audit. Its exact loose reflection specializes to
`replay/P15_3_13_0.lean`, independently compiled warning-fatal with only
`propext`, `Classical.choice`, and `Quot.sound`.

The 165,001-node strict donor P15_6_11_1 (raw SHA-256
`acb72042acfd7a08a37fd8317a372d0551246a4d01c2cfa8eb68b6ff592bfb2e`)
also passed every one of its 96 Q modules, Root, All and the 8-required,
32-audited standard-axiom audit. Its reflected strict profile
`P15_5_10_1.closed_ranked` compiled separately using `StrictReflect` and
the donor theorem. The donor's archived filename is kept unchanged for
the priority workflow. The donor and mirror both use standard axioms only.

The first pass added four direct profile proofs and three checked reflections.
The follow-up adds one direct proof: `P15_3_13_1.closed` passed on the
compressed replay, with the same standard axioms. Neither the 16-label
rung nor the first-failure theorem has been assembled.
