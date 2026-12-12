# Ten distinct multiples in every open 3N window

## Exact result and status

For every natural N, every finite A subset of {1,...,N} with |A| <= 10, and every real x >= 1, there is an injective assignment b:A -> natural numbers such that a divides b(a) and x < b(a) < x+3N. Consequently the repository's existing three-window definition satisfies f3(m)=m for every m<=10.

The source is a complete proof candidate. Kernel certification belongs only to successful builds at the exact commit being reviewed. This isolated project pins Lean 4.36.0 and Mathlib's v4.36.0 commit. It does not change the parent repository's Lean 4.28.0 project. The existing canonical Good/f3 definitions are copied verbatim from research/f3-triangles/F3Nine.lean at d977b52b9428138d164adae07980a37262a88adc and checked literally by check_definitions.py. CanonicalBridge proves the equivalence with the direct matching formulation.

This is a finite three-window variant. The original two-window problem has separate known results. General three-window matching, historical novelty, and Palomar registration are not asserted.

## General neighborhood bound

For every N,k and every finite set S of at least two distinct positive divisors a<=N,
let G be the union of their multiples in the strict integer window (k,k+3N).
The additional theorem integer_neighborhood_square proves 8|S|<=|G|^2, with
no upper restriction on |S|. The numeric theorem two_cut_capacity isolates
the exact arithmetic mechanism: s>=2, s<=lm, s<=mr+1 imply
8s<=(l+m+r)^2.

For m>=2, integrality makes 2s<=m(l+r): if l<=r use the first capacity;
if r<l, the one lost endpoint is absorbed by the at least one extra left
point. Then 4m(l+r)<=(m+l+r)^2. For m=1 the capacities give 2s<=g and
s>=2 gives g>=4. The case m=0 is impossible. The singleton condition is
essential: a=N=1 in (1,4) has two neighbors, so 8>2^2.

This is a neighborhood-cardinality theorem; a general matching lower bound
requires a separate Hall-deficiency argument and is not claimed here.

## Proof: separate cuts, saturation, backwards doubling

Let S be any subset of A and G the union of its multiples in the integer open interval (k,k+3N). Partition G into L=(k,k+N], M=(k+N,k+2N], and R=(k+2N,k+3N). Write s,l,m,r for their sizes. Suppose Hall fails: l+m+r<s<=10.

For every a in S, the consecutive multiples straddling the first cut give an injective map into L x M: their difference is a. Thus s<=lm. The second cut gives an injection into M x R for every a<N. Only a=N may fail at the strict right endpoint, so s<=mr+1. These two separate inequalities force the unique deficient profile s=10,l=r=2,m=5. The first-cut injection is therefore onto L x M.

Write L={u<v}, M={t1<t2<t3<t4<t5}, R={p<q}. Surjectivity says every pair (w,t) in L x M has difference a=t-w in S, with a dividing w. Hence its next multiple 2t-w lies in G. It lies strictly below the right endpoint: the other left point ensures every middle point is strictly below k+2N, because a<=N.

The two successors of t5 exhaust R, giving p=2t5-v. Every successor 2ti-v, i<5, lies between ti and p. Starting from the top and working backwards therefore forces
t5=2t4-v, t4=2t3-v, t3=2t2-v, t2=2t1-v.
Put d=t1-v. Then t2=v+2d and t3=v+4d. Since d is an actual divisor from S and d divides v, v+3d is another required multiple in G, strictly between consecutive middle points t2,t3. Contradiction.

Hall now supplies an assignment for the full A. For real x, take k=floor(x). Every integer in (k,k+3N) belongs to (x,x+3N), so the same injection works. The upper bound f3(m)<=m follows from injectivity into A.

## Formal files

- TenCore.lean: unique deficient profile, backwards arithmetic contradiction, and negative/boundary controls.
- TenHall.lean: actual divisibility neighborhoods, injective cut maps, strict endpoint handling, saturation, Hall, and real-window transport.
- PinnedDefinitions.lean: unchanged Good/f3 statement snapshot.
- CanonicalBridge.lean: exact definition equivalence and Erdos650Three.f3_ten.
- Audit.lean: 16 named transitive axiom reports. The checker permits only propext, Classical.choice, Quot.sound.
- check.py: independent exact-rational bipartite matching, strict-boundary perturbations, pooled-count and missing-multiple falsifiers.

## Replay

From this directory:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean > audit.log
python3 audit_axioms.py audit.log
python3 check_definitions.py
python3 check.py
python3 -O check.py
```

The dedicated workflow checks out the actual pull-request head, records its full SHA, runs the isolated build and audit, and uploads the logs. Passing CI for a different project or an ancestor does not certify these declarations.

## Independent certificates

Concurrent PR #13 proves the same finite conclusion by endpoint deletion. This branch preserves the independently reviewed two-cut saturation argument and makes no priority claim. Its isolated directory is research/f3-two-cut so the two certificates can be reviewed separately.

## Provenance and remaining questions

This completes Svyable's earlier two-cut saturation working proof, including the interval-to-finite transport that its core alone did not certify. An untracked local TenHall working file and earlier development log were recovered, read, and independently reviewed; their build status is not transferred to this revision. The source is AI-assisted. Mathlib is an imported dependency; no outside paper's proof text was copied.

Relevant statement and literature references:
- https://www.erdosproblems.com/650
- https://www.erdosproblems.com/forum/thread/650
- https://arxiv.org/abs/2603.28636
- https://github.com/Svyable/erdos-650/tree/d977b52b9428138d164adae07980a37262a88adc

The next mathematical boundary is eleven elements: the two cut inequalities no longer force the unique saturated 2,5,2 profile. A proof for ten supplies a plan for that case, not its proof status.
