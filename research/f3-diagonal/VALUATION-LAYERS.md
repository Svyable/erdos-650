# Six-hit rows on disjoint valuation layers

Written extension of the routed-grid argument in this branch. It does not close the mixed long-row problem or claim a new Lean theorem.

For a row of step (d>0) with at least six consecutive multiples in the strict window, let (t=v_2(d)). Among the four interior positions of six consecutive hits, some multiplier is 2 modulo 4. Its associated center mark has valuation (t+1). The two adjacent multipliers are odd and opposite modulo 4. Thus the endpoint marks have valuation (t), and after division by (2^t) their residues modulo 4 are opposite. The three-hit packet therefore lies entirely inside the two mark layers (t,t+1). Apply `routed_grid` separately inside each valuation group after dividing by (2^t). Distinct labels within a group remain distinct after division. This gives (q_t\le m_t+m_{t+1}), where (q_t) counts the labels in that group and (m_t) counts supplied marks of valuation (t).

If the occurring valuations are pairwise nonadjacent, the pools are disjoint. Summing for any subfamily proves Hall for mixed six-or-more-hit rows on those valuations. In particular, it works if all occurring valuations have the same parity, even if the hit counts differ. For adjacent occurring valuations the two routings may spend the same marks. Summing over one parity still gives necessary inequalities but does not prove Hall.

The six-hit threshold is sharp for this specific routing: the strict window (4,19), with N=5 and d=3, has exactly five hits with multipliers 2 through 6. None of its three interior multipliers is 2 modulo 4. This is an obstruction to this routing method, not a counterexample to Hall. Exact controls for d and starting multiplier through 256 verified all 65,536 six-hit instances of the valuation and residue assertions.

Base 3 has a related choice: eight hits leave six interior multipliers, including two consecutive multiples of 3, so at least one has valuation exactly one. Its endpoints have residues 1 and 2 modulo 3 after division by (3^{v_3(d)}). This is only a route on the corresponding valuation layers; it does not handle adjacent-layer overlap.
