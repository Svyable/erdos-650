# Open 3N: sixteen one-middle-hit labels

Structural proof by Sven Hardy Benson's #650 research program (source development by Claude),
ported without changing the Lean source from [PR #174](https://github.com/Svyable/erdos-650/pull/174)
at [`521b6c74`](https://github.com/Svyable/erdos-650/commit/521b6c74e22cf54c0e1669fe7f3b55918df47536).

- `F3Book.Window` is the real open window `(x, x+3N)`, with `x ≥ 1`, distinct positive steps at most `N`,
  and the exact set of their integer multiples.
- `F3Book.fiber_sixteen`: for finite cells in ordered outer pools, injective differences,
  and sums in a finite pool, at most 16 cells cannot exceed the sum of the three pool sizes.
  This counts crossed equal-sum pairs by difference class; the graph of each class has distinct edge lengths.
- `F3Book.window_one_mid_sixteen`: at most 16 steps each hitting `(x+N,x+2N]` exactly once are
  never deficient, including the aligned step `N`. Repeated hits in the outer bands are allowed.
- `WindowAnchor.lean` and `MiddleBand.lean` are the exact dependency cone, not a new proof.
  The mixed case with any step having two or more middle hits remains outside this theorem.

For the full argument and credits, see the original
[difference-class proof](https://github.com/Svyable/erdos-650/blob/521b6c74e22cf54c0e1669fe7f3b55918df47536/research/f3-book/FIBER-GRAPH.md),
[middle-band notes](https://github.com/Svyable/erdos-650/blob/521b6c74e22cf54c0e1669fe7f3b55918df47536/research/f3-book/MIDDLE-BAND.md),
and [window-anchor proof](https://github.com/Svyable/erdos-650/blob/521b6c74e22cf54c0e1669fe7f3b55918df47536/research/f3-book/WINDOW-ANCHOR.md).
The full two-row theorem in #174 is not part of this narrow port. The independently checked archival first-failure theorem is unchanged.

Independent native-module warning-fatal compilation and fresh kernel replay:
[run 51996620985](https://github.com/Svyable/erdos-650/actions/runs/51996620985), exact unchanged source blobs.
The included focused workflow repeats this proof and named audits on the port.
