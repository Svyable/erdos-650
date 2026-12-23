# Distinct representatives in an open 3N interval

For arbitrary real phases pᵢ and distinct positive real steps dᵢ ≤ N, choose
distinct representatives from (pᵢ + dᵢℤ) ∩ (x,x+3N). Both ends are excluded.

## Kernel results

* Phase.rank_bound guarantees at least r representatives for m progressions
  whenever r ≤ m and either (r−2)² + 4 < 8m or (r−3)² + 24 < 8m.
  The Lean subtractions use natural numbers. For m ≥ 3 this gives at least
  min(m, max(1 + ⌈√(8m−4)⌉, 2 + ⌈√(8m−24)⌉)) matches.
* Phase.eighty_two gives 28 guaranteed matches from 82 progressions.
  The first inequality alone gives 27. At m=16 both give 13.
* Phase.bounds proves full matching for m ≤ 11 and failure at 17. The
  obstruction uses N=302, x=0 and 17 explicitly phased progressions on
  16 marks. The tables use kernel evaluation. They are derived from the
  17-pair pattern of Svyable/erdos-650 PR 45, rescaled to small integers.
* Phase.exact_obstruction in Solution proves that failure is equivalent to a
  subfamily of k ≥ 12 progressions covered by k−1 points, with
  8k ≤ (k−2)²+4. Every eligible hit must be covered. The proof grows the
  cut menus and applies Hall to a finite union of witnesses. It needs no
  rationality assumption or discretization.

Full matching for 12 through 16 remains outside this Lean certificate.
The separate computational verification does not enter any Lean proof.
No original 2N result or claim to priority is included.

## One shared midpoint

For any k progressions retain both consecutive hits across each cut at
x+N and x+2N, discarding an endpoint equal to x+3N. Let l,m,r be the
numbers of distinct retained marks in the three bands, cutting ties to
the left. Put b=l+m+r. We need only consider b<k.

The first crossing pair determines the step by subtraction. The same
holds for the second pair when present. Only one progression can lose
its right endpoint, since this forces step N. Thus lm ≥ k and mr ≥ k−1.
Consequently l,r ≥ 2 and b² ≥ 4m(l+r) ≥ 8k−4, so b ≥ 9.

Write a and z for the outermost retained marks. When the two pairs
of a progression are (i,u) and (v,j), we have u ≤ v and u−i = j−v.
Hence

    i = a implies 2u ≤ a+z,
    j = z implies 2v ≥ a+z.

Of the first pairs starting at a and the second pairs ending at z,
at most m+1 can occur in total. Only the midpoint can count twice.
This is Phase.fibres. If all second pairs survive, counting the other
pairs gives

    2k ≤ (l−1)m + m(r−1) + m+1 = m(l+r−1)+1.

If one right endpoint is lost, the middle mark x+2N is present but
cannot be a first arrival for any of the other k−1 rows. Their bound is

    2(k−1) ≤ (l−1)(m−1) + m(r−1) + m+1.

For l ≥ 3 this implies the previous inequality too. In both cases,
4m(l+r−1) ≤ (b−1)² gives the sharpened result 8k ≤ (b−1)²+4.

The exceptional l=2 case uses k−1 ≤ 2(m−1), so k ≥ b+1 forces k ≥ 11.
For r=2 the pair count gives 2k+7 ≤ 3(b−1). For r≥3 we have
k+9 ≤ 2(b−1). Squaring either proves the same result for k ≥ 11.
Phase.budget checks the integer arithmetic.

## A second pair of outer marks

This argument uses only progressions with both cut pairs present.
Let a<b be the two smallest left marks, y<z the two largest right marks.
Compare the first pairs starting at a with the final pairs ending at y.
For a shared middle coordinate u, the latter pair forces 2u−a ≥ y.
Thus a progression beginning its first pair at a and reaching u must
immediately jump into the right band. Its next point 2u−a lies in {y,z}.
There are at most two such u. Reversing the argument, the first pairs
starting at b and the final pairs ending at z share at most two middle
coordinates, since 2u−z must be a or b.

The two groups therefore cost at most 2m+4 slots in total. The remaining
rows cost at most (l−2)m+(r−2)m. Restoring at most one progression that
misses the right band yields

    2k ≤ m(l+r−2)+6, hence 8k ≤ (b_total−2)²+24.

Here b_total is the total number of marks, earlier called b. The band
separation and the fact that consecutive hits are exactly one step apart
are essential. See Phase.extremes and Phase.cut_both.

## From counts to matching

A deficient family with at most 11 labels would have b ≤ 10 and
8(b+1) ≤ (b−1)²+4, impossible. For arbitrary family size n, add n−q
common dummy points to each menu. A failure of Hall would imply
b+n−q < k, so q−2 ≥ (b−1)+(n−k). Since b ≥ 9, squaring gives
(q−2)²+4 ≥ 8n. Similarly q−3 ≥ (b−2)+(n−k), so the second count yields (q−3)²+24 ≥ 8n.
Together these contradict either sufficient condition on q. Dropping
the dummy assignments leaves at least q genuine representatives.

## Standalone replay

Use the files in this directory alone with elan, git and Bash on Linux.
Run `bash verify.sh` from a fresh copy. The script fetches pinned upstream
Mathlib dependencies, compiles both modules separately in a clean temporary
directory with warnings fatal, checks the axiom reports, and runs
`leanchecker --fresh -v Solution`. No project artifacts or donor files are
used. Upstream library caches speed up elaboration. The fresh kernel replay
rechecks imported declarations as well.

For manual inspection start with Hit and Good at the top of Challenge,
rank_bound near the end, and bounds on its last lines. The Challenge
contains proofs too, to avoid any holes. Neither module imports the other.
Comparator targets bounds, rank_bound and eighty_two. The additional residual theorem
is audited in Solution only. The metadata and configuration are a draft,
pending independent Comparator validation and registry review. Isolate this
directory as a project before registry intake. The surrounding repository
includes an independently licensed classical port.

## Prior work and credit

Sven Hardy Benson, with AI assistance for the proof and Lean implementation.
The integer pattern is from https://github.com/Svyable/erdos-650/pull/45.
The two-cut idea builds on the repository's integer-window arguments.
Van Doorn, Li and Tang, https://arxiv.org/abs/2603.28636, pp. 1–2,
solve the common-origin problem for multiplier 2 and discuss extension
below 3. They report an earlier √(6m) distinct-multiple count at 3.
That count concerns the size of the union. Here the argument obtains
a matching for arbitrary real phases and controls every subfamily.
Targeted searches for arbitrary phases, 3N, distinct representatives and
the 8m bound did not establish priority. No first-discovery claim is made.
