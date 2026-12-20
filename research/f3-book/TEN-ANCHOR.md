# No ten-hit anchor

Research direction and upper/lower-bound pincer design: **Sven Hardy Benson (Svyable)**.
This is a written, non-enumerative reduction for the exact open-3N variant.
It uses the earlier written short-step theorem and not either two-row scan.

**Claim.** In a deficient family of at most 16 full rows, every row has at most nine hits.

**Proof.** By [the short-step theorem](SHORT-STEP.md), each step is at least
\(3N/10\), so an open interval of length \(3N\) contains at most ten multiples
of any selected step. Suppose a step \(d\) has ten hits. Its span is \(9d<3N\),
so \(3N/10\le d<N/3\). The family has at most five marks off the \(d\)-lattice.
Call this number \(t\).

The [off-pair injection](RATIO-EIGHT.md) charges each row to a commensurate
slot \(k=2f/d\), an unordered pair of off marks, or the single possible
two-hit exception \(f=N\). There are at most five slots, \(k=2,3,4,5,6\):
\(k=1\) gives \(f=d/2<3N/10\), and \(k\ge7\) gives \(f>N\).
Thus the row count is at most \(5+\binom t2+1\), whereas a deficit
needs at least \(11+t\). For \(t=0,1,2,3,4\), the upper bounds are
\(6,6,7,9,12\), each strictly below the required count.
At \(t=5\), the upper and lower bounds both equal 16.

Equality requires every slot, in particular \(f=3d/2<N/2\). A full
\(f\)-row has at least six hits: with at most five, adding one stride
of endpoint slack on each side would give \(3N\le6f<3N\).
Its consecutive indices include at least three odd indices. Their marks
are off the \(d\)-lattice and share residue \(d/2\) modulo \(d\)
(integrality of \(f\) forces \(d\) even). Their three pairs have gaps
divisible by \(d\), so none can be charged to a noncommensurate row:
its gap would be \(f'\) or \(2f'\), with \(d\nmid 2f'\).
Equality needed every off pair. Contradiction.

The mechanism is sharper than the global slot estimate: the very slot
needed to reach capacity makes capacity unattainable. The Lean file checks
the ledger, not the open-window-to-ledger map. The short-step and ten-hit
cuts leave nine hits as the next single-anchor boundary. No claim of an
enumeration-free proof of the full first-failure theorem.
