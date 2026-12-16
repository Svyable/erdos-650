# Large-row double intersections in strict open 3N windows

For distinct labels 2N/3 < a < b ≤ N, two common marks x < y
force y−x = 4a = 3b. Since y−x+a and y−x+b exceed the
window length, x and y are the ends of both rows. The a-row
has exactly five marks, the b-row four. Lean proves the gap
and the exclusion of all other multiples; the intervening
multiples are in the open interval by monotonicity.

The resulting exceptions form a matching: the smaller and larger
roles have disjoint ranges (a < 3N/4 and b > 8N/9), and
the ratio fixes the other label. As a pruning rule, the sum of
the row counts of unordered mark pairs can exceed the count
in the union by at most min(number of five-mark rows,
number of four-mark rows), when all considered labels exceed
2N/3. This combinatorial corollary is written, not part of this Lean file.

The threshold is sharp in the limit: N=4t+1, a=3t, b=4t,
with x=12t and y=24t in the open interval starting at 12t−1,
for t ≥ 3. It rules out two overlaps whenever both labels are
at least 3N/4. Coverage of all rank-fifteen windows remains open.

Local replay: Lean 4.33.1, warnings as errors, two standard-only
axiom audits. This repository pins 4.28.0; dedicated CI replays
that exact toolchain. The finite Python controls are not the proof.
