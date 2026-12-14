# Semantic bridge for the packed fourteen-label certificates

Base: PR #68, `086f3f02d3d8bfcd0691fa9d6cc2d52a70127f41`.
No modifications to its checker, patterns, or enumeration.

## What is proved

`BridgeCore.lean`: a generic signed-digit transport theorem over integers.
If the weighted coefficient sum has all digits strictly between -B and B,
B>0, and its packed value is zero, all coefficients vanish. The packed
linear combination therefore evaluates to zero at **every** integer
valuation. A sum of nonnegative terms with one strictly positive term
cannot do so. The proof is by list induction, not a numerical oracle.
The additional generic `rigid_slack` theorem forces a row to be tight
when its positive integer weight exceeds the entire nonnegative slack.

`PackedAdapter.lean`: the literal `checkPackedPattern` in
`MiddleThreeCore.lean` implies this transport theorem without a separate
digit-bound premise. It decodes the original bit fields and all 18
linear form kinds. A row has sum of absolute sparse coefficients at
most 4. At most 20 rows, each with weight magnitude <=200, give each
combined coefficient magnitude <=16000 <100000. Out-of-range variable
indices are assigned zero, matching the original powB definition.

`StrictAdapter.lean`: explicit evaluation of each form on the original
14 variables. `checked_no_model` requires only the geometric sign
semantics for each term: equalities zero, weak inequalities nonnegative,
strict inequalities positive. The checker's own positive strict-weight
test supplies the strictly positive product, and the coefficient signs
come directly from the checker. Thus every accepted packed Farkas
certificate rules out every integer valuation satisfying its rows.

The two exceptional leaves have identical forced-gap patterns:
AP(0,4,10), AP(0,5,11), AP(1,5,10), AP(1,6,11).
Their four decoded equations force x4-x0=x6-x1, by the exact combination
(-1,-1,+1,+1) and cancellation of 2. `gap_fixture_excludes` checks
this directly for arbitrary integer coordinates.

## Verified locally

All four modules (including unchanged MiddleThreeCore) replayed
with Lean 4.33.1, pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`,
warnings fatal, exit 0, and the named bridge declarations use only
propext, Classical.choice, Quot.sound. No proof placeholders or
native evaluation. Exact-head dedicated CI added, not presumed green.

## Remaining bridges

This removes the numerical-to-symbolic certificate wall. It does not
establish that the C enumerator is complete, that every geometric window
generates an enumerated leaf, or that the certificate selected for that
leaf consists only of valid geometric rows. Those three transport steps
remain. The two gap certificates need the corresponding cut-gap
injectivity hypothesis, supplied by the actual-window adapter. Existing
18,876 pattern checks remain in #68's workflow; their validity has not
been re-run here. No unconditional proof of f3(14)=14, priority claim,
merge, or Palomar action.
