# Rooted support trees: a different representation of Hall obstructions

This is a new formulation in this repository, not a new claim of classical Hall
or hypergraphic-matroid theory. Donor: Svyable/unsolved-math-lab #151 at
4ec9f12082b2a66ccd91c198be8f6ef7398510a0, which proves that a minimal
deficiency circuit has |S|=|G|+1 and each nonempty U⊆G touches at least
|U|+1 rows. The exact actual-window transport in that branch is separate;
no kernel status transfers across the two repositories.

Define a rooted certificate: every mark m labels one edge between two
distinct supporting rows (strides). The child map is a bijection from G
to S minus root. A natural rank strictly increases from parent to child.
No new marks or artificial edges are permitted. This is a labeled spanning
tree, because every nonroot row has exactly one incoming edge, rank
prevents cycles, and the root is the only row with no incoming edge.

Forward: for ANY root, strict expansion pays its removal. Hall matches
the marks bijectively to all remaining rows. Consider alternating reachability
from root: an original mark supported by a reached row reaches that mark's
matched child. If a row is unreachable, its matched mark is unreachable.
The complete neighbor set of all such marks is contained in their own
distinct child set, contradicting strict expansion. Assign each child
its shortest-path distance and take its last predecessor as parent.
The child matching's injectivity identifies the last mark uniquely.

Converse: for any nonempty mark subset U, its children give |U| distinct
rows. The parent of a minimum-rank child is outside these children.
Thus the complete neighbor set has at least |U|+1 rows. Cardinality
follows from the child bijection. A tree is an exact alternative to the
dual cuts, not just a collection of degree constraints.

Actual-window adapter: marks(k,N,a) is the open integer interval filtered
by divisibility. Every tree edge is a shared multiple of its two distinct
strides. Future attack: impose the simultaneous progression constraints
on tree incidence (differences of adjacent tree-edge marks at one row
are nonzero multiples of that row). Sum or optimize over the tree rather
than enumerate every subset cut; the tree need not have bounded degree.
A star is a genuine abstract counterexample to a degree-two restriction.

No f3(13) claim. No historical priority, registry submission, or inherited
Lean status. This is a candidate formalization in the existing problem
repo, with isolated pinned Lean 4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
The exact original minimal-deficiency-to-dual transport from #151 is still
a separate source; the new theorem begins at its explicit conclusion.

Reproduce: dedicated CI or lake env lean -DwarningAsError=true
SupportTree.lean in the pinned Mathlib checkout; python check.py normally
and optimized. The independent replay exhausts all abstract incidence
graphs through four rows and all roots, not all arithmetic windows.

## Provenance and independent exact replay

The equivalence is an instance of the classical Lovász hyperforest-trimming criterion, surveyed in “How to see the forest despite the trees”, https://doi.org/10.1112/jlms.70668, section 3.1. The contribution here is the rank-oriented, actual-divisibility formulation and Hall/alternating-path proof plan, not discovery of the abstract equivalence. No outside proof source was copied.

Independent V8 replay exhausted 4,165 labeled incidence graphs through four rows, 16,585 root tests, and 1,024 strict-expansion graphs. Each root test compared strict subset expansion against an independently constructed child bijection and reachability tree. No failures. This is not a proof of arbitrary graph size. The committed Python checker and Lean audit remain pending.
