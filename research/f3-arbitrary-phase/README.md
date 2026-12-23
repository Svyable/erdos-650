# Distinct representatives in an open 3N interval

For arbitrary real phases pᵢ and distinct positive real steps dᵢ ≤ N, choose
distinct representatives from (pᵢ + dᵢℤ) ∩ (x,x+3N). Both ends are excluded.

## Kernel results

* Phase.rank_bound guarantees at least r representatives for m progressions
  whenever r ≤ m and (r−1)² + 4 < 8m. For positive m this gives at least
  min(m, ⌈√(8m−4)⌉) matches. At m=16 this bound gives 12.
* Phase.bounds proves full matching for m ≤ 10 and failure at 17. The
  obstruction uses N=302, x=0 and 17 explicitly phased progressions on
  16 marks. The tables use kernel evaluation. They are derived from the
  17-pair pattern of Svyable/erdos-650 PR 45, rescaled to small integers.
* Phase.exact_obstruction in Solution proves that failure is equivalent to a
  subfamily of k ≥ 11 progressions covered by k−1 points, with
  8k ≤ (k−1)²+4. Every eligible hit must be covered. The proof grows the
  cut menus and applies Hall to a finite union of witnesses. It needs no
  rationality assumption or discretization.

Full matching for 11 through 16 remains outside this Lean certificate.
The separate computational verification does not enter any Lean proof.
No original 2N result or claim to priority is included.

## The argument

Split the window into (x,x+N], (x+N,x+2N], (x+2N,x+3N).
Keep both endpoints of the consecutive step crossing each cut when
inside the window. For any k labels let L,M,R be the numbers of distinct
retained points in the three bands. A crossing pair determines the step
by subtraction. Thus LM ≥ k and MR ≥ k−1, since only the unique possible
step N can lose its last point. Writing b=L+M+R gives

    b² ≥ 4M(L+R) ≥ 8k−4.

Add m−r common dummy points to every menu. If a subfamily failed Hall,
then b+(m−r)<k. Necessarily b≥8, and r−1≥b+(m−k). Squaring gives
(r−1)²≥b²+8(m−k)≥8m−4, a contradiction. Remove the dummy assignments.

## Why ten works

If ten labels fit on at most nine marks, the two product bounds force
(L,M,R)=(2,5,2). Thus all ten pairs at the first cut occur. Write a<b
for the left points and t for the largest middle point. The pair (a,t)
forces t < x+2N because t−a ≤ N and a<b ≤ x+N. The progressions
through (a,t) and (b,t) next hit 2t−a and 2t−b in the right band.
For any earlier middle point v, the progression through (b,v) has
last middle hit at most t, so its first right hit is at most t+v−b,
strictly below both. Three right points contradict R=2.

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
Comparator targets bounds and rank_bound. The additional residual theorem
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
