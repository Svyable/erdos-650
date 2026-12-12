# Eleven distinct multiples in every open 3N window

## Exact target and status

For every natural N, finite A contained in {1,...,N} with |A|<=11,
and real x>=1, there is an injective choice of natural multiples b(a)
such that a divides b(a) and x<b(a)<x+3N. In the repository's existing
definition this is:

    Erdos650Three.f3_eq_le_eleven (m : Nat) (hm : m <= 11) : f3 m = m
    Erdos650Three.f3_eleven : f3 11 = 11

The complete source is a proof candidate until the exact-head build and
named axiom audit pass. There is no analytic, probabilistic or sieve
hypothesis in the target. This is the three-window variant; the original
two-window problem was resolved by van Doorn, Li and Tang. Historical
priority for this finite extension has not been established.

Parent: Svyable/erdos-650 PR12,
dc7e4b94ac7d660486a26d419774f59728a76d19.
The parent Good/f3 definition snapshot is checked literally against
research/f3-triangles/F3Nine.lean at
d977b52b9428138d164adae07980a37262a88adc.
Its CanonicalBridge supplies the proved definition equivalence.
The updated parent was independently certified at its exact head in run
48985506997. All four parent modules are rebuilt in this project's dependency closure;
their earlier status does not certify this extension.

Lean: leanprover/lean4:v4.36.0.
Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The repository's older main-project toolchain is unchanged.

## Proof

For a Hall subset S, let G be all its multiples in the integer open
interval (k,k+3N). Partition G into L=(k,k+N], M=(k+N,k+2N],
and R=(k+2N,k+3N). Write their cardinalities as l,m,r.

Consecutive multiples straddling the first cut inject S into L x M,
because their difference recovers the divisor. At the second cut all
divisors below N inject into M x R. Thus s<=lm and s<=mr+1.

The parent ten-element theorem deals with s<=10. A deficient eleven-set
must have |G|=10: any ten-subset already has ten distinct representatives.
The two product capacities then leave exactly:

    (l,m,r)=(2,6,2), (3,4,3), or (3,5,2).

### Nonexceptional endpoints: the two extreme rows share one center

Suppose N is absent from S, or N does not divide k. Both cut maps now
contain all s labels. Let ell=min G, rho=max G; they belong to L and R.

If (ell,t) is a first-cut edge, its next multiple 2t-ell is also in G.
Consequently 2t<=ell+rho. If (t,rho) is a second-cut edge, its preceding
multiple 2t-rho is in G, so ell+rho<=2t. The two distinguished extreme
rows therefore contain at most m+1 edges in total: the two ranges cover
M, and their intersection has at most the single midpoint.

All other rows contribute at most (l-1)m+m(r-1). Hence

    2s <= (l-1)m + m(r-1) + m + 1
       = m(l+r-1)+1.

With s=11 and l+m+r=10 this is impossible in all three profiles.
This is a restriction from actual multiples and chronology of the
two cuts, absent from the separate product bounds.

Strictness is checked explicitly. For a<N the successor stays below
k+3N. If a=N, it stays inside precisely in this nonexceptional case.

### Aligned endpoint: a predecessor encoding and a repeated-gap obstruction

Suppose N belongs to S and N divides k. Put p=k+N in L and q=k+2N in M.
The first-cut column q contains only (p,q). Any other boundary-row edge
(p,t), with a=t-p<N, has the distinct preceding multiple p-a=2p-t in
L minus {p}.

Encode nonboundary edges into (L minus {p}) x (M minus {q}), encode
(p,q) as (p,p), and encode each other boundary edge as (p,2p-t).
The encoding is injective, giving

    s <= (l-1)(m-1)+l = m(l-1)+1.

When l>=3, equality is impossible. Equality would cover the full
encoding space. Choose distinct u,v in L minus {p}; surjectivity
supplies t_u+u=t_v+v=2p and all off-rectangle edges. In particular
(v,t_u) and (u,t_v) would have equal gap t_u-v=t_v-u, contradicting
injectivity by divisor. The bound is therefore strict when l>=3.

This eliminates the three aligned profiles: the respective bounds
are s<=7, s<9, and s<11.

Hall's theorem now gives all eleven representatives. For real x>=1,
k=floor(x) transports every integer representative from (k,k+3N) into
(x,x+3N). The upper bound f3(m)<=m follows from injectivity into A.

## Hypothesis ledger

| Bridge | Source hypotheses | Certified target after build |
|---|---|---|
| midpoint_capacity | Finite M, one natural cut c | Two half-range cardinalities sum to at most |M|+1 |
| cut_capacity | Actual finite edge subsets, chosen extreme rows, two midpoint inequalities | Joint edge count bound |
| boundary_capacity | Distinguished row/column, actual predecessor membership, unique gaps | Boundary capacity and strict equality obstruction |
| eleven_window_card | Positive labels <=N, finite neighborhood containing every relevant multiple, |S|<=11 | |S|<=|G| |
| integer_matching | A subset of {1,...,N}, |A|<=11 | Injective integer representatives in the strict open 3N window |
| matching_of_card_le_eleven | Same A, real x>=1 | Full real-window matching |
| f3_eq_le_eleven | m<=11, unchanged Good/f3 definitions | f3(m)=m |

No finite test result enters a mathematical proof. No all-endpoint
claim about Erdős460 is imported or inferred.

## Verification

Run from this directory:

    lake update
    lake exe cache get
    bash check.sh

The workflow explicitly checks out the PR head SHA. It records the head,
compiles the entire eight-module dependency closure with warnings fatal,
requires 29 named transitive axiom reports (14 parent, 15 new), permits
only propext, Classical.choice and Quot.sound, and rejects four corrupted
audit controls. It separately invokes leanchecker. A fresh git archive
then rebuilds all project modules and repeats the audit and kernel replay,
sharing only the pinned dependency cache.

The independent JavaScript oracle enumerates multiples using remainder
tests rather than the proof's cutLast formulas. It checks 392,804 Hall
subsets in 360 small windows, 372,325 nonexceptional cut bounds, 20,479
aligned-endpoint bounds, 20,233 strict refinements, 6,000 explicit
eleven-element matchings, and 18,000 exact rational endpoint transports.
It uses BigInt bitsets, integer arithmetic and explicit exceptions.
Normal Node and jitless Node are both required.

The strict endpoint control N=2,k=2,a=2 has first pair (4,6), whose
successor 8 equals the excluded upper endpoint. The abstract (3,4,3)
counts pass both product bounds but omit a forced successor. These
prevent silently deleting the two substantive mechanisms.

## Remaining frontier and scope

The new capacity argument also suggests the general WRITTEN consequence
8|S| <= (|G|-1)^2+8, with +4 in the nonexceptional case. That all-size
actual-window transport is not a separate Lean declaration in this
version and is not used to assert an all-size matching formula.

The next finite target is f3(12); the proof here does not settle it.
The general three-window function, historical novelty, and all of
Erdős460 remain open in this work. No merge, Palomar action, upstream
submission or outreach is authorized by this draft.

Primary context:
- https://arxiv.org/html/2603.28636v1 (the paper's extension covers 2<=c<3;
  its introduction records the older square-root-of-6m bound at c=3).
- https://github.com/Svyable/erdos-650/pull/12 (pinned parent).
- https://github.com/Svyable/erdos-650/pull/8 (earlier finite AP obstruction;
  not a dependency of the new extremal proof).

AI-assisted proof search and formalization; independent agents reviewed
the endpoint cases and ran a separate arithmetic oracle. These reviews
do not constitute an external referee report.

Additional hypothesis-deletion controls retain the generic boundary frame
while separately deleting gap uniqueness or predecessor closure. The actual
singleton N=1,k=1,A={1} also falsifies the regular inequality without its
endpoint restriction. All are checked independently; no fixture is an
obstruction to the proved eleven-element theorem.
