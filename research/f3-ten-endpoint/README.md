# Ten distinct divisors in an open 3N window

## Exact target and labels

The contribution proves the unconditional statement
`Erdos650TenEndpoint.f3_eq_of_le_ten (m : ℕ) (hm : m ≤ 10) :
Erdos650Three.f3 m = m`, with `f3` imported from
`research/f3-triangles/F3Nine.lean` on this repository's main branch.

In ordinary terms: if `A ⊆ {1,...,N}` has at most ten elements,
then every real open interval `(x,x+3N)`, `x ≥ 1`, contains a
different multiple for every member of A.

This is the 3N free variant, not a new solution of the already solved
2N problem. There is no unproved arithmetic hypothesis in the statement.
Proof status is determined by the exact-head **F3 ten endpoint exclusion**
CI job. The source is a written Lean proof until that job passes.
Finite computations are independent controls, not universal certification.
Historical novelty is not established; no Palomar submission is made.

## Mechanism

For each divisor a, let c be its first multiple strictly above the
integer left endpoint X. Select pairs of multiples whose gap is either
a or 2a, permitting the wider gap only when N < 2a. These pairs are
globally distinct because their gap identifies the divisor.

The old model treated every divisor a=N as exceptional. This model
distinguishes its two-multiple aligned case from its three-multiple
unaligned case. Let r count the aligned exceptional divisor, t the
nonexceptional exact three-multiple blocks, h the possible divisor
2a=N, P the number of selected pairs, s the divisor count, and g the
neighborhood count. Lean proves

    P + 2t + 4r + h = 5s,       2P ≤ g(g-1),       3s ≤ P+2r,
    r ≤ 1,                     h ≤ 1.

Each good block lies strictly in the three thirds and has a distinct
step. The existing distinct-gap AP theorem bounds t by six if g≤9.

If r=1, both internal boundary anchors X+N and X+2N are actual
neighbors. Every good block avoids them: any coincidence would force
a fourth multiple. Removing the two anchors leaves at most seven
coordinate points. Pairwise projection bounds then give t≤4, without
a distinct-gap assumption.

Thus 2t+4r≤12 in either case. For a hypothetical Hall failure g<s≤10,
the small values g≤7 contradict 3s≤P+2r; g=8 and g=9 contradict
5s≤P+13. Hall's theorem and the exact floor transport finish the
statement for all real offsets x≥1.

## Provenance and proof boundaries

- Pair-slot construction adapted from this author's PR #6,
  commit c3e1f752948524ed6524a8307f64b01cedb9a0c5.
- Distinct-gap nine-point capacity imported from
  `research/f3-ten-gap/DistinctGap.lean`; this CI recompiles it.
- Canonical `Erdos650Three.f3` and its upper bound imported from
  `research/f3-triangles/F3Nine.lean`; this CI recompiles it.
- The endpoint exclusion and seven-point capacity are in `Endpoint.lean`.
- No proof or permission is borrowed from the separately licensed
  classical port in `Solution/Port.lean`; that module is not imported.
- van Doorn, Li and Tang, arXiv:2603.28636, solve the interval range
  2 ≤ c < 3 and explicitly distinguish c=3. Their theorem alone
  does not imply this 3N claim.

The next distinct target is f3(11). This proof does not assert it:
at s=11,g=10,r=0,t=5,h=0,P=45 all the current scalar budget inequalities
are feasible. That tuple is a method boundary, not a counterexample.

## Reproduction and acceptance gate

The workflow checks out the PR head SHA explicitly and records it.
It clones Mathlib at 065356127b1dc0016f66b7283ce0ce2c4055aa55,
whose toolchain is leanprover/lean4:v4.35.0-rc2. The clone's dependency
manifest pins its transitive packages.

In that Mathlib workspace, copy `DistinctGap.lean`, `F3Nine.lean`,
`Endpoint.lean`, and `F3Ten.lean` from the paths above, then run:

```sh
lake exe cache get
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/DistinctGap.olean DistinctGap.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/F3Nine.olean F3Nine.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Endpoint.olean Endpoint.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/F3Ten.olean F3Ten.lean
```

CI separately checks all 17 named audits, requires no admissions or
native evaluation shortcuts in the proof path, and replays
`check_ten.py` under both Python modes (normal and optimized).
The final ten-case axiom audit covers every imported proof dependency.
Only propext, Classical.choice, and Quot.sound are allowed.

## Concurrent work

PR #12 independently targets the same ten-element statement through separate
cut capacities and saturated-multiple closure. This packet uses endpoint
exclusion and lives in its own directory and workflow. Neither proposal
establishes historical priority or transfers certification to the other.
