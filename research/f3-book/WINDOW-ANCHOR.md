# Nine hits force a boundary case

Upper/lower-bound strategy and research direction by **Sven Hardy Benson (Svyable)**.

Let S be a set of at most sixteen distinct positive steps at most N. Let M
be the union of their multiples strictly in (x, x + 3N), with real x ≥ 1.
Suppose |M| < |S|. Fix **any** selected step d. Write h for the number of
marks divisible by d and t for the number of remaining marks.

**Theorem.** We have h ≤ 9. Equality forces exactly sixteen steps and
six outside marks. In particular, at most fifteen steps force h ≤ 8.

### Proof

Take an integer A with |A − x| < 1. Every integer strictly between A
and A + 3N lies in the original window. Counting consecutive multiples gives

    3N ≤ (h + 1)d ≤ (16 − t)d.

A row f in this smaller window has at least three hits unless f = N
and N divides A. Allow one exception for this row, only if selected.

**Decode a step from a pair.** For each pair of outside marks with gap g,
return g/2 if d divides g or g > N, and return g otherwise. Integer
division is harmless because every doubled gap used below is even.

Consider f with d not dividing f. Two consecutive hits cannot both be
on the lattice. Adjacent outside hits decode to f. Without such a pair,
four consecutive hits must alternate. The two on-lattice hits show that
d divides 2f, so the two outside hits decode to f as well. With only
three hits, 3N ≤ 4f. The pattern outside–inside–outside still decodes to
f because 2f > N. Only inside–outside–inside can escape, and then d divides 2f.

Thus every step beyond the pair images and the exception occupies a slot
k = 2f/d. This integer satisfies 2 ≤ k ≤ 2N/d. An odd slot also requires
3N ≤ 2kd. In particular k = 1 is impossible. Counting the possible slots gives

| Range of 3N/d | Slots sufficient to cover the remaining steps |
| --- | --- |
| ≤ 6 | 2, 3, 4 |
| (6, 10] | 2, 4, 5, 6 |
| (10, 11] | 2, 4, 6, 7 |
| (11, 12] | 2, 4, 6, 7, 8 |
| (12, 13] | 2 through 8 |
| (13, 16] | 2 through 10 |

Assume h ≥ 9. Then t ≤ 6. For t = 0, 1, 2, 3, 4 the bound
|S| ≤ binom(t,2) + slots + 1 gives at most 10, 10, 11, 11, 12
respectively. At t = 0 the first inequality alone ties the required 10.
Equality would force h = 9, hence 3N ≤ 10d and at most four slots,
a contradiction. Each other bound falls short of 10 + t.

At t = 5 at most four slots remain. Hence 15 ≤ |S| ≤ 10 + 4 + 1 = 15.
This forces h = 9 and uses the exception, so N belongs to S and N divides A.

**The exceptional row pays for itself.** If N ≤ 3d, slot 6 is either
unavailable or already represents N. The shorter range N ≤ 2d has only
three slots to begin with. In either case four slots including the
exception suffice.

Suppose instead 3d < N. Since 3N ≤ 10d, we have N < 4d, so d does not
divide N. Neither A + N nor A + 2N lies on the lattice. Indeed, if
A + iN were on it for i = 1 or 2, the ten consecutive lattice points

    A + i(N − 3d) + jd,    j = 0, …, 9

would all lie strictly between A and A + 3N. This contradicts h = 9.
The two outside marks are a pair of gap N, which decodes to N itself.
Again at most ten pairs and four slots cover the rows, contradicting 15.

Only t = 6 remains, forcing h = 9 and |S| = 16. ∎

[Lean proof](WindowAnchor.lean) — F3Book.window_no_ten,
F3Book.window_boundary and F3Book.window_fifteen. The declarations use the
exact real-window union. No maximal-row hypothesis is needed.
This leaves the six-outside case at sixteen and families with at most
eight hits per row for a search-free proof of the threshold. The separate
[certificate proof](../f3-kernel-trees/FirstFailure.lean) treats the full threshold.
