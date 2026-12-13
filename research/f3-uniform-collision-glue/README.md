# Uniform collision sieve and middle-cut glue

Stack on verified finite core PR #48, head ea7ac1dab621125c96e33514b750d064eff331c4.
**Lean candidate pending exact-head replay; no inherited proof status.**

The written collision inequality from the pure-three proof has a stronger
window adapter than "exactly three multiples". For regular windows, assume
each label has at most one multiple in (k+N,k+2N]. The first multiple
strictly after k+N and the last multiple at or below k+2N both belong to
that interval, so they are equal. The consecutive predecessor and successor
are in the left and right half-open bands (strict right endpoint). The
only exception to that last statement is a=N dividing k; explicitly excluded.

WindowGlue.lean constructs the endpoint grid, preserving literal gap
injectivity, cardinality, sum inventory, and total mark budget.
CollisionBound.lean counts ordered collisions via fibers and crosses
columns; no numerical cutoff or assumption on q. Apex.lean composes these
to give the three pair capacities and, for every natural t,

    2*t*q <= min(l,r)*(l*r-q) + m*t*(t+1).

The full pure-three exclusion theorem from PR #48 still needs Lean
adapters for full-translate rigidity, refined cross-set overlap, and the
rank packet completeness. Only the finite core at #48's exact head is
already certified. No claim of full f3(16)=16.

Written consequence of the completed pure-grid argument: in a regular
Hall-deficient integer window with 14–16 labels, at least one label must
have two or more multiples in the middle half-open band, not merely
four or more multiples somewhere. The aligned N exception remains a
separate lane. Controls at N=10:
a=8,k=7 has offsets 1,9,17,25 (four multiples but one middle);
a=7,k=3 has offsets 4,11,18,25 (two middle).
Do not treat a long menu as automatically breaking the pure-grid reduction.

Next exact wall: charge the difference of the two middle cut partners
for every broken label to the same 15-mark Hall neighborhood. The
regularity and unique-middle hypotheses cannot be assumed without proof.
No Palomar/upstream submission, no priority claim.
