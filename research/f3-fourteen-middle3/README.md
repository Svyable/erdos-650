# Open 3N windows through fourteen labels

## Uniform reduction and independent replay

For any integers k and N, take at most fourteen distinct labels in [1,N].
The target is an injective choice of a multiple of each label in the **open**
interval (k,k+3N). This is the length-three variant. The original Erdős
problem concerns length 2N.

**Lean proves the reduction unconditionally.** An actual failure of Hall's
condition yields a family of ordered pairs of progressions that passes
all the search conditions and admits no gap contradiction.
`PacketRanks.matching_of_coverage` then proves the matching statement
assuming precisely `PacketRanks.Coverage`. The C++ replay checks that
finite premise externally. **Coverage remains unproved in Lean.** No
priority or unconditional formal matching claim is made here.

1. [PacketWindow.lean](PacketWindow.lean) uses Mathlib's finite Hall theorem.
   If a subset of labels has only n distinct available multiples, with
   n smaller than its size, keep any n+1 labels and all n marks.
   In the exceptional case N is among those labels and divides k. Remove it,
   retain both anchors, and search for n active labels. Otherwise search
   for n+1. Sorting the marks and locating both cuts gives the ranks.
   There is no need to assume the smaller matching cases or pad the set.
2. [WindowBudget.lean](WindowBudget.lean) bounds the number s of middle
   multiples of any active label by three. Indeed, if s ≥ 4 then
   18 + 2|D| ≤ m(l+r), whereas l+m+r ≤ n ≤ 13 and |D| ≥ n make
   m(l+r) < 18 + 2|D|. The three possible menus give the blocks
   in [PacketRanks.lean](PacketRanks.lean).
3. [PacketRules.lean](PacketRules.lean) constructs a family with exactly
   one block per active label. Its two triples keep the matching.
   Increasing both outer endpoints weakly increases the middle rank,
   with equality only for identical endpoints. Each cut edge determines
   its label. The file also verifies extra translated and interior
   comparisons that the new enumeration can omit.
4. [PacketClosure.lean](PacketClosure.lean) works with equalities
   of interval lengths. Two equal lengths can be transposed to the other
   two sides, added end to end in either order, or halved when both
   intervals have known midpoints. The rules start only from progressions.
   An equality between properly nested intervals contradicts strict order.
   Equal lengths on two different edges of the same cut contradict
   label uniqueness. The old four-triple exception is an instance
   of the general `rectangle` lemma.

### Reproduce the finite evidence

From this directory, using GCC with libstdc++:

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror gap_search.cpp -o /tmp/gap_search
/tmp/gap_search > /tmp/forward
/tmp/gap_search --reverse > /tmp/reverse
cmp /tmp/forward /tmp/reverse
tail -1 /tmp/forward
```

[gap_search.cpp](gap_search.cpp) enumerates the three alternatives of
`Shape` for all 0 < L < H < n ≤ 13 and both exceptional flags. It
checks pairwise `Ordered` and distinct cut edges by building the compatibility
graph. Each target clique occurs once by branching on its last vertex
in the current ordering. Each greedy color class is independent, so a
prefix with too few colors cannot complete the clique. For each complete
family, the program closes the gap equalities under the rules above.
Every successful union decreases the number of classes. An unresolved
family is printed and fails the run.

| Number of marks n | Complete families |
|---|---:|
| 3 through 10 | 0 |
| 11 | 91 |
| 12 | 13,017 |
| 13 | 3,795,988 |
| **Total** | **3,809,096** |

Both vertex orders give the same per-profile counts across 572 profiles.
The first recorded contradiction is nesting in 1,747,390 families and
a cut collision in 2,061,706. Controls require the four-triple rectangle
to fail and a realizable triple system to survive. The exact-head
[semantic workflow](../../.github/workflows/f3-packed-semantic.yml)
checks both orders, compiles the Lean modules with warnings as errors
and audits the printed axioms.

The remaining formal task is a kernel proof of `Coverage`, including
the finite search and its contradictions. This route does not depend on
the older profile-specific reductions, the LP certificates or their
membership in generated leaves.

---

## Earlier five-profile certificate

Exact scope: computational certificate plus Lean finite core, stacked on
the ordered-reflection / packet-adapter branch (#39/#42, with #63 merged).
It excludes the remaining regular fourteen-label / thirteen-mark open-`3N`
profiles `(3,7,3)`, `(3,6,4)`, `(4,6,3)`, `(4,5,4)` and the aligned
strict profile `(3,5,3)` at the packet level below.  Together with #42
(`(5,3,5)` closed, eight regular profiles), #63 (`(3,5,5)`, `(5,5,3)`,
`(4,4,5)`, `(5,4,4)`), and #41 (aligned `(2,7,2)` closed, `(3,5,3)`
isolated), every fourteen-label / thirteen-mark profile is now excluded
at packet level.  This does **not** by itself give a Lean proof of
`f3(14)=14`: enumeration completeness and the actual-window adapter for
these profiles are written/computational here, not kernel-composed, and
the exactly-thirteen-marks reduction uses `f3(13)=13` (#37, stacked
draft).  It does not address the original open-`2N` Erdős problem.  No
novelty or priority claim (priority provisional, unaudited).

## Joint missing-cell bound and actual cut adjacency

[WindowBudget.lean](WindowBudget.lean) proves a uniform replacement for the separate profile calculations. Take a finite set D of distinct active labels in [1,N]. Omit N when N divides k. The finite set A must contain all active multiples in the open interval (k,k+3N), and may contain additional marks. This allows aligned anchors to stay in A. Let l,m,r count the three bands and let a be any active label with s ≥ 1 middle multiples. Then

    2(s−1)² + 2|D| ≤ m(l+r).

The two cuts are constructed by integer division at k+N and k+2N. Their edges have distinct positive gaps equal to the labels. For the second cut the right endpoint is strictly inside the window because equality would force the excluded aligned label.

Write x,z for the outer counts belonging to a. They are each at least s−1. Charge a used multiple-of-a gap b **on either cut** to the first middle multiple minus b, in the left band. This bounds each rectangle's occupied cells by x. The two missing contributions together are at least x(s−2)+sz ≥ 2(s−1)² for s≥2. For s=1 ordinary edge counts suffice.

With at most 13 marks and at least 13 active labels the right side is at most 42. Thus s≤3 without inspecting the profile. `Data.adjacency` identifies the entire middle set from the two cut endpoints. For three middle terms it supplies both additional outer translates. The bound uses `Data.small` or the weaker band-sum input of `Data.thirteen`.

This verifies one pruning step of the fourteen-label search. It leaves the full enumeration, packet-to-leaf translation and certificate membership to be proved.

## Packet, menus, and the exact adjacency

Bands are half-open: `L=(k,k+N]`, `M=(k+N,k+2N]`, `R=(k+2N,k+3N)`, with
13 marks ranked `0..12`.  Regular windows have 14 labels and 14 edges on
each cut.  In the aligned case (`N` a label, `N|k`) the strict profile
`(3,5,3)` is the full half-open profile `(4,6,3)` with anchors
`x3=N`, `x9=2N` after translating `k=0`; removing the exceptional `N`
menu leaves 13 labels, all `<N`, and 13 edges on each cut.  The packet
row of a middle mark collects rank triples `(i,t,j)` of progressions
through `t` arising from a first-cut edge `(i,t)` or a second-cut edge
`(t,j)` (#42 `packet_translation`, profile-independent; the same
antichain/compatibility argument applies to the aligned rows after
removing the exceptional edge, whose successor `k+3N` is outside the
open window).  Rows are antichains, pairwise compatible (no triple of a
lower row dominates a triple of an upper row in both coordinates), left
count is first-cut indegree, right count is second-cut outdegree.

For a label `a`, its menu is the set of multiples of `a` in the window,
split as `X,Y,Z` over the three bands, `s=|Y|>=1`.  If `s=1`, the
previous multiple lies in `L` and the next in `R`: one crossing triple
`i<l`, `j>=l+m`.  If `s>=2`, the first middle term gives a left-only
triple `(i,t0,t1)` (`i<l`, `t1` middle) and the last gives a right-only
triple `(t_{s-2},t_{s-1},j)`; interior middle terms give no packet
triple for this label.  Hence left-only and right-only triples match
bijectively by label, crossing triples are the `s=1` menus, and

- `s=2`: left `(i,t0,t1)`, right `(t0,t1,j)`;
- `s=3`: left `(i,t0,t1)`, right `(t1,t2,j)`, with a further left term
  (so `i>=1`) and a further right term (so `j<=11`);
- `s>=4`: excluded below.

This exact adjacency replaces the loose generalised matching of #63
(`lf.t<=rt.i`, `lf.j<=rt.t`), which is the main enumerator speedup:
e.g. `(4,6,3)` drops from 4,060,924 loose leaves to 1,736
translated-valid leaves, `(4,5,4)` from 3,104,376 to 14,442, and
`(3,7,3)`/`(3,6,4)` (which timed out at 120s under the loose matching)
finish with 86 / 1,685 leaves.

## Rectangle missing-cell budget: `s<=3` and the `s=3` budgets

Let `E`, `F` be the two cut edge sets (exceptional aligned edge removed).
For a label `a` with menu `X,Y,Z`, `|Y|=s`:

- `|X|>=s-1` and `|Z|>=s-1`: the middle span is `<N`, so
  `(s-1)a<N`; stepping back from the last multiple `<=k+N` (resp.
  forward from the first multiple `>k+2N`) gives `s-1` multiples in
  `L` (resp. `R`).
- Occupied cells of `E` in `X x Y` number at most `|X|`: an occupied
  cell has gap `b` divisible by `a`, gaps of distinct cut edges are
  distinct, and `b |-> w+a-b` (with `w` the last `a`-multiple `<=k+N`)
  injects such gaps into `X`.  Hence at least `|X|(s-1)` cells of the
  rectangle are missing from `E`.
- Occupied cells of `F` in `Y x Z` number at most `|Z|+1`: the map
  `b |-> w'-a+b` (with `w'` the first `a`-multiple `>k+2N`) injects
  such gaps into the `a`-multiples in `(k+2N,k+3N]`, which is `Z` plus
  possibly the single endpoint `k+3N`.  Hence at least
  `|Z|(s-1)-1` cells of the rectangle are missing from `F`.

For `s>=4` this forces at least 9 missing first-cut cells or at least
8 missing second-cut cells.  The remaining profiles have missing
budgets `lm-T` / `mr-T` equal to `7/7` for `(3,7,3)`, `4/10` for
`(3,6,4)`, `10/4` for `(4,6,3)`, `6/6` for `(4,5,4)`, and `11/5` for
aligned `(4,6,3)` with `T=13`; each is below at least one bound, so
`s<=3` everywhere.  For `s=3` the same rectangles give the budgets
used during row search:

```
indeg(t0)+indeg(t1)+indeg(t2) <= 3l-4,
outdeg(t0)+outdeg(t1)+outdeg(t2) <= 3r-3,
```

since at least 4 first-cut cells in columns `t0,t1,t2` and at least 3
second-cut cells in rows `t0,t1,t2` are missing.

## Translated missing-cell test

An `s=3` menu has consecutive terms `w, x_i, x_{t0}, x_{t1}, x_{t2},
x_j, z` with step `a`, where `w` is a further left mark of rank `<i`
and `z` a further right mark of rank `>j`.  The translated pairs
`((w,t0),(i,t1))` and `((w,t1),(i,t2))` have equal gaps `2a` and `3a`
within each pair, so neither pair can be fully occupied in `E` (cut
gaps are distinct); similarly `((t0,j),(t1,z))` and `((t1,j),(t2,z))`
for `F`.  The enumerator filters `s=3` adjacency by the existence of
ranks `ip<i`, `jp>j` passing this test; the relevant `E` columns and
`F` rows are final once the right row `t2` is chosen, so the filter is
sound during partial row search.  This is the translated-missing
budget that removes most leaves before the LP stage (e.g. `(4,5,4)`:
85,404 exact-adjacency leaves, 14,442 after the translated test).

## Enumerator completeness

`gen3.c` enumerates, for each middle rank `t`, every antichain row:
subsets `I` of `[0,t)` and `J` of `(t,12]` with `|I|=|J|`, paired in
decreasing `j` order, excluding triples with both ends middle
(`i>=l`, `j<l+m`), which cannot arise from a cut edge.  Row left/right
counts are bounded below by `T-(m-1)l` / `T-(m-1)r` (other rows have
indegree `<=l`, outdegree `<=r`).  Search prunes only by: exact count
suffix bounds; row compatibility via the frontier
`bestJ[i]=max{j : chosen triple with first coordinate >=i}`; and the
partial menu matching (chosen right-only triples must match distinct
earlier left-only triples under exact adjacency, budgets, and the
translated test — the actual menu matching restricts to such a
matching).  In the aligned case row `t=9` has no triple with `i<4`:
`i=3` is the removed exceptional edge and `i<3` has gap `>N`.  At a
leaf, left-only and right-only counts balance.  Replay independently
recomputes matchings and requires exactly one translated-valid
matching per leaf.

## LP certificates

Marks translated by `-k` satisfy `0<x0<...<x12<3N`, band inequalities
`x_{l-1}<=N<x_l`, `x_{l+m-1}<=2N<x_{l+m}`, progression equations
`x_i+x_j=2x_t` for packet triples, matched-menu gap equalities, gap
bounds `<=N` (strict `<N` aligned, plus anchors `x3=N`, `x9=2N`), and
for `s=3` menus the extra-term inequalities `2x_i-x_{t0}-x_0>=0`,
`x_12-2x_j+x_{t2}>=0`.  Each leaf is killed by an exact integer Farkas
pattern (nonnegative weights on inequalities, free weights on
equations, zero total form in `x0..x12,N`, positive strict weight), or
— for the two structured `(4,5,4)` survivors, which are LP-feasible —
by an exact forced equal pair of left gaps, contradicting cut-gap
distinctness.  `certificates.json` stores 18,876 deduplicated patterns and a
pattern index per leaf; `replay.py` (stdlib only, exact integer
arithmetic) reruns the enumerator, recomputes the unique matching,
verifies every pattern, and checks each pattern's terms occur in its
leaf.  Controls: enumerator regression against #63 counts
(`(3,5,5)=275`, `(4,4,5)=565` under exact adjacency), rectangle-budget
boundary, tampered-pattern falsifier, loose-adjacency falsifier, and a
positive forced-gap control.  Replay passes under `python3` and
`python3 -O`.

| profile | translated-valid leaves | Farkas | forced-gap |
|---|---:|---:|---:|
| `(3,7,3)` | 86 | 86 | 0 |
| `(3,6,4)` | 1,685 | 1,685 | 0 |
| `(4,6,3)` | 1,736 | 1,736 | 0 |
| `(4,5,4)` | 14,442 | 14,440 | 2 |
| aligned `(3,5,3)` | 16,374 | 16,374 | 0 |

## Lean finite core and residual

`MiddleThreeCore.lean` proves abstract Farkas soundness, the rectangle
budget arithmetic (`s>=4` missing bounds and the `s=3` indeg/outdeg
budgets as finite inequalities), and kernel-checks the deduplicated
Farkas patterns (`decide +kernel`) with standard-axiom audit.  It does
not formalise enumeration completeness or the actual-window adapter.

Exact residual / next flip: a Lean composition
`packet_leaf_of_window` for these five profiles (regular adapter is
#42's `packet_translation` plus menu matching and rectangle budget;
aligned adapter needs the exceptional-edge removal) together with a
kernel-checked enumeration, then composition with #37/#39/#41/#42/#63
and the exactly-thirteen-marks reduction, would promote this to a PURE
`f3(14)=14`.  Until then the label is computational/written exclusion
of the last profiles, not a kernel-certified theorem.

## Reproduce

```sh
F3_MATHLIB=/path/to/pinned/mathlib bash research/f3-fourteen-middle3/check.sh
```
