# Open-3N first-failure frontier: four-middle rigidity at sixteen labels

**Status:** exact Lean core numeric consequences. **Not** a proof of
`Erdos650Three.f3 16 = 16`. **Not** the original length-2N problem.

## Mathematical input (existing, externally composed)

[WindowBudget.Data.budget](../f3-fourteen-middle3/WindowBudget.lean) on
[the draft semantic bridge PR #72](https://github.com/Svyable/erdos-650/pull/72)
proves, for any label `a`, three bands with counts `l,m,r`,
`d` distinct active labels, and `s` selected middle multiples, that

    2(s-1)² + 2d ≤ m(l+r).

Its exact formal statement quantifies over natural `t` with `t+1 ≤ s`
and has left-hand side `2*t*t + 2*d`; use `t=s-1` only when `s>0`.
The numeric file here assumes the inequality directly. It does not
import or silently inherit the status of PR #72.

## Four new boundary consequences (Lean 4.33.1, core only)

1. **Universal 16-label numeric bound:** for at most 15 distinct marked
   positions, at least as many active labels as marks, and the displayed
   budget, `s ≤ 4`. Thus any five-middle menu contradicts the two-cut
   budget; the earlier 14-label proof had established `s ≤ 3` at
   13 marks.
2. **Scope sharpened:** the four-middle possibility in these budgets
   requires `n=14` with `6 ≤ m ≤ 8` or `n=15` with
   `5 ≤ m ≤ 10`. This list is exhaustive for the *numeric
   necessary condition*, not a list of actual deficient windows.
3. **Sharp 5/5/5 equality case:** if 16 active labels occupy an
   `l=m=r=5` fifteen-mark window and one label has at least four middle
   multiples, the individual missing-cell inequalities force exactly
   three left multiples, four middle multiples, three right multiples.
   Both cut bounds saturate. The corresponding balanced numeric
   inequality has equality `2·3²+2·16=5·(5+5)=50`.
4. **Falsifier:** a fifth middle multiple in that balanced profile
   would demand `2·4²+2·16=64 > 50`.

The structural rigidity in item 3 is **conditional on the two specific
cut inequalities** in `WindowBudget.budgets`. It is not a proof that
the `(5,5,5)` sixteen-label profile cannot exist.

### Why this matters for the six unresolved 16-label representatives

The symmetric regular `(5,5,5)` flags `00` representative is one of
the six cases left unknown by the symmetrized two-cut encoding in
[research/f3-sixteen-symmetrized](../f3-sixteen-symmetrized/README.md).
A four-middle label there is now forced into a **zero-slack**
configuration. This should be passed to the certificate search before
more broad SMT runs; it may substantially prune the symmetric case.

For other unresolved profiles the same deficit yields a small positive
slack. It does not by itself exclude them.

## Gap and next composition

The exact next step is to instantiate the core numeric conclusions
using the actual `Data.budget` and `budgets` proofs of PR #72, then
use equality of missing-cell budgets to force **individual occupied-cell
structure** or a gap collision. Without this, neither `Coverage` in
PR #72 nor the sixteen-label apex theorem is established.

Dilation [PR #52](https://github.com/Svyable/erdos-650/pull/52)
proves `f3(16)=16` implies all smaller perfect cases; the seventeen-label
obstruction is [merged PR #45](https://github.com/Svyable/erdos-650/pull/45).
Combining them would give first-failure threshold 17 **only after**
the actual sixteen-label theorem is proved.

## Verification

- `FourMiddleNumeric.lean`: Lean core `import Lean`,
  `warningAsError`, no Mathlib, no `sorry`, `admit`, `native_decide`,
  or custom axioms. The finite tables used by the proof are kernel-checked
  via `decide`.
- `check_numeric.py`: independent finite arithmetic and deliberately
  invalid five-middle controls. Run with and without Python optimization.
- Exact-head GitHub Actions compiles the Lean file and verifies the
  allowed transitive axiom set `{propext, Classical.choice, Quot.sound}`.
  CI results must be inspected for the actual PR head before claiming
  exact-head certification.

All new mathematics here is elementary necessary-condition analysis;
no novelty or Palomar/submission claim is made.
