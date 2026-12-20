# Two eight-hit rows are impossible in a deficient open-3N packet

**Written corollary, not a new Lean theorem or submission.** The quarter-anchor arithmetic core was checked at [04e2eef](https://github.com/Svyable/erdos-650/commit/04e2eef75931178ad88d3d3632407a09642790c9); the full real-window adapter is still needed. This argument does not change the independently verified first failure at 17.

Fix a common strict real window (x,x+3N), with N a positive integer and x≥1. A row of step f consists of every multiple of f in the window, where 1≤f≤N. In a family of at most 16 distinct steps with fewer marks in the union than steps, at most one row can contain eight or more hits. Consequently at most one step can be at most N/3.

**Union bound.** Take steps d<e with r and s hits, and let k be their number of common marks. If k>0, compare the two tails from their respective first and last common marks. On each tail the d-row has at least as many marks since its spacing is smaller. Between successive common marks the distance is a positive multiple of both d and e. The number of d-steps is strictly greater, giving at least one more interior mark in each of the k−1 gaps. Thus r−s≥k−1 and the union has size r+s−k≥2s−1. If k=0, the span bounds (s−1)e<3N≤(r+1)d imply r≥s−1, yielding the same union bound.

**Saturation.** Two rows with at least eight hits already cover at least 15 distinct marks. Deficiency forces exactly 16 labels and exactly 15 marks, all on the two anchor rows. Every label f with at least three hits has two of its first three consecutive hits on a common anchor lattice. Their difference is f or 2f, hence d divides 2f or e divides 2f. By the [quarter-anchor exclusion](RATIO-EIGHT.md), d,e>N/4. Each lattice admits at most seven distinct steps f≤N, counted by the positive integers 2f/d<8 or 2f/e<8. At most one extra label is left: any row of at most two hits satisfies 3N≤3f and therefore f=N. This gives at most 7+7+1=15 labels, a contradiction. Finally, if f≤N/3 then its row size h satisfies 3N≤(h+1)f and h≥8.

**Sharp test of the union bound, not of deficiency.** At N=15, x=5, d=5, e=6, both rows have eight hits and their sole common mark is 30. Their union has 15 marks.

**Formal seam.** The exact quotient indices of a full f-row are the integers from floor(x/f)+1 to ceil((x+3N)/f)−1, inclusive. Formalize this or an equivalent strict-endpoint specification once, then reuse it for the quarter-anchor and two-row bounds. Shrinking to the strict floor window preserves a matching implication but not the eight-hit count of the original row.
