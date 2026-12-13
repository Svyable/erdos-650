# Two-sided attack: dense anchor capacity and actual witness basin

Scope: open 3N variant of Erdős 650. No claim of global f3(16)=16.
Two independent new results (written plus checked computation; Lean
declarations and generated concrete endpoint theorem await CI).

## 1. Uniform lower-side dense-anchor capacity

Let S be an inclusion-minimal deficient family of q distinct positive
integer labels <=N, in an open window of length 3N. Its exact mark union
G has q-1 elements (by Hall minimality). Choose any anchor label a with
M multiples in the window. Its own menu is precisely the marks in G
divisible by a. Let T be the remaining t=q-1-M marks.

Every label b has at least three consecutive multiples, except possibly
the single label N at an exactly aligned origin. Classify each
nonexceptional b as follows, using a consecutive triple of multiples
p,p+b,p+2b inside G.

* Commensurate: a divides 2b. Write 2b=k*a, with a distinct positive
  integer k for each such b. Because the window has M anchor multiples,
  3N <= (M+1)*a (the first/last gaps to the endpoints are at most a).
  Thus 3k <= 2(M+1), and there are at most floor(2(M+1)/3) such labels.
* Full outside difference: if a does not divide 2b, at most one of the
  three marks belongs to the anchor. If two adjacent marks are in T,
  the unordered pair uniquely determines b. There are at most C(t,2).
* Half outside difference: in the remaining case the endpoints u,v
  are in T and the midpoint belongs to the anchor. Thus b=(v-u)/2,
  a divides u+v, and a does not divide v-u. Such pairs have opposite,
  unequal nonzero residues modulo a. The resulting graph is a union of
  disjoint complete bipartite graphs on the opposite residue classes,
  possibly with missing edges, so at most floor(t^2/4) edges. For
  t<=3 it suffices to note no triangle can occur: if a divides u+w
  and v+w, it divides v-u, a contradiction.

Assign each label just one class, preferring the full-pair case.
Pairs within a class uniquely determine the gap, so no double counting.
Allow one additional label for the possible aligned two-mark exception.

    q <= floor(2(M+1)/3) + C(t,2) + floor(t^2/4) + 1.

For 14<=q<=16 and t<=3, substitution M=q-1-t gives a strict
contradiction. Therefore every such hypothetical minimal obstruction
has M<=q-5, and every label satisfies (q-4)*a>=3N. This is a uniform
necessary restriction, not a proof that all labels have a unique middle
multiple. It also applies to an integer-endpoint reduction of a real
window (the contained strict integer window preserves a failure).
The new analytic capacity and all transport steps are written; the
Lean candidate covers the triple dichotomy, half-triangle obstruction,
quotient cap, numerical contradiction and phase compatibility, not yet
the complete finite set counting / actual-window adapter. No inherited
status from the digit theorem #53.

For any nonempty T0 subset of G, the owners of T0 have cardinality >=
|T0|+1. Otherwise removing the owners leaves a proper deficient subset
with at most |G|-|T0| marks. ReverseHall.lean proves the abstract
finite-set statement, including the all-marks and empty residual cases.
For a fixed rational ratio a/b=h/k in lowest terms, actual integer labels
have common divisor d=a/h=b/k, and first-cut marks u,v satisfy
v-u=d*j with -k<j<h. This is stronger than a free-phase AP relaxation.

## 2. Upper-side actual endpoint is exactly one circuit

Use the Lemm-derived 17-label witness from PR47 (Marius Lemm,
arXiv:1404.3745v2, Theorem 2.1; source pin bfc8a771e4aab19f3aedba6b7496f86d72a370a4).
N=1811, origin X=10560216278952803440879138996347219778358565593624.
The 17 labels and 16 offsets are reconstructed in local_window.py.
No donor source code or paper text is copied. For all 1811 labels,
the true offset menu is range(a-X%a,3N,a). The checker independently
constructs and verifies an injective legal assignment of every one of
the 1794 outside labels to offsets outside the 16 marks, and one
assignment of the other 16 seed labels for each of 17 deletions.

Hence any subset of [1,1811] is matchable iff it does not contain the
entire known 17-set. The abstract gluing and cardinality converse are
in CircuitCore.lean. generate_lean.py emits a concrete theorem
Erdos650Circuit.Lemm.exact_window with explicit balanced lookup and
inverse tables. The Lean checker verifies legal arithmetic offsets,
inverse identities, neighborhood coverage, and the gluing theorem
using ordinary decide only. Generator output is untrusted until it
passes the kernel. It is not a general f3(16) theorem.

## 3. Bounded two-parameter search

Enumerate every integer origin X+t, -100<=t<=100 and 1790<=N<=1830.
For each of 8241 windows, compute a matching of all labels 1..N using
exact residues. 8211 have full matchings; 30 have the same unique
17-label obstruction; there are no higher-deficiency cases.
For each deficient window independently recompute and validate a
matching of ALL N-1 labels after deleting each of the 17 circuit
members (510 full deletion certificates). Thus uniqueness is not
inferred merely from a single maximum matching or a maximal seed.

The deficient windows are exactly
    1811<=N<=1814 and -11<=t<=-3*(N-1811).
The seed's latest excluded preceding multiple is at relative offset
-11, and earliest excluded following multiple at 5433. Strict
endpoints explain the triangular plateau. The exact scan covers only
this finite rectangle; no global claim. Any real origin between
tested integer origins contains its floor-origin strict window, so
no <=16 obstruction arises there either for the tested N.

## 4. Mixed-middle attack and residual

The new anchor cap, pair-owner surplus and ratio-phase compatibility
are candidate strengthening cuts for the existing PR51 full-menu SMT.
In exploratory local tests, its 17-label positive control remains SAT
with the applicable cuts; targeted 15/16 profiles time out (UNKNOWN).
No new solver exclusion or new smaller witness is claimed. The
decisive residual is mixed-middle/extra-multiple histories with at
least four marks outside every label's own menu. Complete the
combinatorial-to-Lean counting adapter or derive a uniform charge
there; continue the unrestricted counterexample search independently.

Run local_window.py, anchor_check.py, and compile scan.cpp with g++ -O3.
CI generates LemmWindow.lean and checks it and the three committed
Lean modules at pinned Mathlib/Lean. No Palomar/FC submission, no
priority assertion. Numeric window scan computational; new Lean
proofs uncompiled at creation.
