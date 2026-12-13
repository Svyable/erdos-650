# Erdős 650: gap-word containment certificates

AI-assisted independent research formulation, 2026-12-12. **Not a proof of f3(12) or a historical-priority claim.** Parent main 5dfe738e9acb0ffa156b9777fcf5ef77f38bfa62. The original 2N problem is solved (van Doorn–Li–Tang, https://arxiv.org/abs/2603.28636); recent local PRs #14/#16 prove the 11-label free variant and #17/#18 attack 12. This packet does not duplicate those conclusions or copy the unlicensed classical port.

## New search representation

Sort the actual neighborhood y_0 < ... < y_(g-1). A divisor row records the ranks of its consecutive multiples. A slot (label,i,j) means y_j-y_i=a_label, not merely that both integers are divisible by a_label. Every genuine grid induces Realizes on the slots (the finite coordinate list can be extended strictly past its last entry). No converse is asserted: arbitrary order-word realizations need not come from a common interval/CRT shift.

If an a-slot properly contains a b-slot in rank order, positivity of elementary gaps forces a>b. Store a→b. A directed cycle is impossible before assigning coordinates, estimating scalar budgets, solving linear equations, or checking divisibility. Disjoint subslots inside an outer slot additionally imply a≥b+c. If b,c>N/2 and a≤N, this is impossible even with touching endpoints.

Concrete strict 3-cycle (no shared slot and no opposite edge):
A=(0,1,4), B=(1,3,6), C=(0,2,5,6).
A's [1,4] contains B's [1,3]; B's [3,6] contains C's [5,6]; C's [0,2] contains A's [0,1]. Hence a>b>c>a. Pairwise checking alone does not detect it. The independent census of all 3- and 4-point rows on seven coordinates gives 5,156 triples with no shared slot and no two-cycle, four of which have a directed three-cycle. The acyclic control A=(0,2,4), B=(0,1,2) is realizable.

## Lean targets and gates

GapWord.lean defines the order-word abstraction, proves strict containment, packed-step capacity, Boolean edge-check equivalence, nonempty walk soundness and a literal 3-cycle contradiction. The source is a proposed proof until exact-head CI runs. CI installs pinned standalone Lean 4.36.0 (independent of repo's 4.28 Mathlib port), uses fatal warnings, audits all eleven named declarations against standard axioms and independently checks the order-type census in Python and Python -O. No proof admission intended.

## Exact wall / next flip

Use this filter in the remaining f3(12) geometry profiles of PR #18, then introduce integer linear forms on positive elementary gaps and short Farkas-style nonnegative combination certificates. Acyclic is only necessary, not sufficient; the solver must retain each exact consecutive gap equality, endpoint inequalities, distinct divisors, and true arithmetic realizability. Prove an interval-to-word adapter from the unchanged neighborhood and slot construction and replay any final witness in the canonical Hall wrapper. Do not certify f3(12) from this abstraction alone. No upstream or registry submission.
