# Port 03 — arithmetic Hall critical cuts

Source: PaperLib Hall/CriticalSet at 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Independent proof specialized to actual divisor neighborhoods in parent PR23
(dad027ff381d9f041c0248ad771220d869c73d9b), with explicit adapter.

For a fixed finite multiples window V and label universe U, signed deficiency
δ(S)=|S|-|neighbors(V,S)|. If A and B attain the maximum δ over subsets of U,
then A∩B and A∪B also attain it, and the neighborhood of the intersection
equals the intersection of neighborhoods. Every common realized multiple
therefore has an actual common divisor label. A least-cardinality critical
set lies inside every critical set; positive critical sets cannot be disjoint.

Local strict verification of HallCritical.lean on v4.35.0-rc2: exit 0,
seven named standard-only reports, no admissions. Python normal and -O
each passed 8,192 arithmetic instances, 57,743 critical pairs, 3,842
positive cores and two falsifiers. The new Adapter.lean and actual
parent toolchain v4.36.0 require their own literal-head CI.
No transfer of parent proof status, no f3(12) claim.

Next: apply primitive exclusive/common-divisor cuts to the actual core;
prove the remaining arithmetic contradiction in the strict 3N window.
A minimal deficient subset need not be a maximum-deficiency subset;
the checker explicitly distinguishes them.
