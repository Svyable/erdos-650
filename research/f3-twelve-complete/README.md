# Distinct multiples through twelve labels in an open 3N window

**Unconditional, formalized.** For every natural N and every subset A of
{1,...,N} of size m at most twelve, every real x ≥ 1 admits an injective
assignment of positive integers b(a) with a dividing b(a) and
x < b(a) < x + 3N. In the existing Erdos650Three namespace this gives
`f3_eq_of_le_twelve` and in particular `f3_twelve : f3 12 = 12`.
This addresses the 3N variant only. The original 2N question remains separate.

## Removing both boundary points

Fix a subset S of labels and let G contain all its multiples inside
(k,k+3N), with no outside points. For any integer c between k+N and k+2N
inclusive, form two open strips (c−N,c) and (c,c+N). The lemma
`strict_cut` injects S without N into the product of the corresponding
point sets. There is no bound on the number of labels in this lemma.

For each a < N use positive distances (u,v) with endpoints c−u and c+v.
Write r for c mod a.

| Condition | Distances |
| --- | --- |
| r ≠ 0 | (r,a−r) |
| r = 0 and 2a ≥ N | (a,a) |
| r = 0 and 2a < N and c mod 3a = a | (2a,a) |
| remaining case | (a,2a) |

All distances are strictly smaller than N, and both points are multiples.
For ordinary labels the sum recovers a. Among the replacements the minimum
recovers a. A symmetric replacement cannot be ordinary because its sum is
at least N. The only ordinary competitor for an asymmetric replacement is
3a, and the orientation avoids its remainder. The orientation matters even
at k=12, N=4, c=16. The ordinary label 3 occupies (1,2), so label 1
must use the reverse orientation if using this asymmetric replacement.

If N belongs to S and N divides k then the two interior anchors k+N and
k+2N belong to G. Delete them and let u,v,w count the points in the three
remaining open strips. Applying the injection at both anchors gives

    |S| − 1 ≤ v min(u,w),      u+v+w = |G| − 2.

Under a Hall deficiency put t=|S|−1, so u+v+w ≤ t−2. For 2 ≤ t ≤ 11,
v min(u,w) ≤ (t−2)²/8 < t. Smaller t is impossible by the two anchors.
Lean checks the integer inequalities directly in `aligned_arithmetic`.

## Completing Hall

For all other nonempty S, the arithmetic cut graphs of [#22](https://github.com/Svyable/erdos-650/pull/22)
apply. At size twelve use `regular_twelve_window` directly. At smaller
sizes use `extreme_capacity` from the same source. If l,m,r are its
strip sizes, then l,r ≥ 1 and 2|S| ≤ m(l+r−1)+1. Under deficiency
m ≤ 10 and the bound is impossible for |S| ≤ 11. The empty case is immediate.

`all_windows` and `nat_windows` combine the cases. Taking k=floor(x),
every integer in (k,k+3N) is inside (x,x+3N). Thus each subset satisfies
Hall's inequality for the original real neighbors. Mathlib supplies the
injection. The existing upper bound `f3_le` gives equality. There are
no analytic hypotheses or outstanding paper steps in this result.

## Reproduce

Base 90013f747c3572d02f00611c78f9477e2f44acdf. The dedicated replay
uses Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474. This is an isolated build.
It checks the three parent blob hashes, recompiles Extremal and Regular
unchanged, and replaces the single broad Mathlib.Tactic import in a
temporary copy of F3Nine with the explicit imports in Imports.lean.
The definitions and proof text are unchanged. No parent files are edited.

With elan and Python 3 installed, from the repository root run

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib-pinned
git -C mathlib-pinned checkout 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib-pinned && lake exe cache get)
F3_MATHLIB="$PWD/mathlib-pinned" bash research/f3-twelve-complete/replay.sh
```

Expected output includes 47 standard-only axiom reports (13 new),
21,360 cut tests and 14,112 independent augmenting-path matching instances
in normal and optimized Python. These experiments are regression checks.
No enumeration is used as evidence for the general Hall theorem.
