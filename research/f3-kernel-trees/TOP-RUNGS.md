# Assemble the 17 threshold from three Lean modules

The claim is about the open-3N variant. The 17-label obstruction is already
in the imported bridge. A proved statement `KernelBridge.Covers 13` rules
out Hall deficits with up to 13 available marks (up to 14 labels).
The two remaining slices use 14 and 15 marks respectively.

1. Keep the checked lower-rank `Coverage.olean` built with `F3_NMAX=13`.
   Replay the pinned lower build if there is no portable cache. Do not
   substitute a passing CI link for its compiled theorem.
2. Build `KernelBridge.lean` and `RungApex.lean` in the same compatible
   Lean environment as the profile proofs. For each of `n=14,15`, use
   `F3_RANK_ONLY=1 F3_NMAX=$n F3_MIRROR=1 python3 coverage.py --required`
   for the representative list. Feed all certified representative module
   names to `coverage.py WORK ...` with the same environment values, then
   compile the generated `Rank$n.lean`. The module proves the statement for
   every profile of that exact rank, not just the listed representatives.
3. Run `F3_NMAX=15 F3_COMPOSE_RANKS=1 python3 closure.py WORK`.
   Compile the resulting `Closure.lean` and require the standard-only
   axiom audit of `KernelClosure.f3_exact` and
   `KernelClosure.first_failure`.

Keep compiled outputs for all three inputs on the same Lean path; each
must use the same profile definitions and pinned toolchain. The top-level
import will fail if either rank proof is absent. Strict profiles always
require their own proof: the loose mirror theorem does not apply to them.

The split gives 37 nontrivial profiles at 14 marks (29 representatives)
and 48 at 15 marks (38 representatives). These are manifest sizes,
not counts of missing or closed profiles. This change does not claim
either upper slice or the final threshold has been certified.
