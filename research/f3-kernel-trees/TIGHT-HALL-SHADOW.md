# Tight two-ended Hall cover

**Scope:** Lean soundness for an individual key cut, plus exact controls on a
real branch prefix. No generator or checker change; no whole-profile closure.

A full packet extension of size r injects into the left keys and into the
right keys separately. If a vertex cover has just r tagged keys, no extension
edge can use both ends of the cover. Choose one covered key for each edge,
preferring its left key. If a selected block has both keys covered, its extra
right key is unused by that injection and no other matching edge can use it.
So an r-edge completion would inject into fewer than r keys.

`TightHallShadow.excludes_of_tight_cover` formalizes this statement. Read the
existing solver's live blocks through their tagged keys; do not identify a left
key with a right key just because their raw rank pairs agree. The checker
adapter still has to prove the supplied cover hits all live blocks and preserve
state when deleting the candidate. A valid cover of size r+1 does not imply
the cut. Shared keys between two selected edges also invalidate the argument.

Exact control (run from any cwd): `python3 -O tight-hall-control.py`. On
P14_4_10_0 after selecting (1,5,6,5,6,10), there are 95 compatible live blocks
and 14 additions are needed. Maximum key matching is 14. A cover of size
14 rejects 21 double-hit blocks. For each, the control checks that the
remaining candidate graph is covered by at most 12 keys against 13 required.
A single-hit control edge does belong to a full key matching. This says
nothing about satisfying the rest of the progression conditions.

Both Lean statements passed Lean 4.33.1 with warnings fatal at Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, standard axioms only.

Next experiment: on a bounded fixed holdout slice, prioritize the double-hit
edges, and on the include branch issue the existing short cover/colour
certificate, without a new token. Compare visited nodes, LP calls and exact
Lean replay. Add a checked bulk mask only if the experiment pays for it.
