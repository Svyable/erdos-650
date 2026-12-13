# Erdős #650 aligned (3,5,3) fourteen-label residual — packet hunt (partial)

## Verdict
**No verdict yet: no SAT packet found, no UNSAT range for the full packet.**
Exact partial results below; the decisive missing step is named at the end.
Nothing here excludes (3,5,3) or proves f₃(14).

## Packet as tasked (abstract, stronger than actual slot geometry)
Strips width W=N, strict offsets L={l₁<l₂<l₃}, M={m₁<…<m₅}, R={r₁<r₂<r₃}
⊂ [1,W−1] (positions L, W+M, 2W+R; anchors W, 2W). E⊆L×M, F⊆M×R,
|E|=|F|=13, edge gap = label < W, E gaps distinct, F gaps distinct, gap sets
equal. In offset form with d = l−m (E) resp. d = m−r (F): gap = W−d, so
E edges need m<l, F edges r<m, and the two 13-element d-sets coincide.
Successor: 2m−l ∈ {0} ∪ R ∪ (M−W). Predecessor: 2m−r ∈ L ∪ {W} ∪ (W+M).

⚠️ Caveat vs PR41 actual geometry (read via `gh api` plain text only):
actual cut slots for a label a dividing the cut have gap 2a or 3a, not a,
and successor/predecessor have overshoot exceptions (PR41
`minLeft_successor`, `predOvershoot`). So this packet is a **strengthening**:
packet-UNSAT would not by itself close (3,5,3) without an anchor-edge /
exception accounting; packet-SAT would show extra arithmetic is needed.

## Exact search results (this lane)
- Z3 encoding (`search353.py`), **nosucc control** (distinct equal d-sets,
  no succ/pred closure): UNSAT for W = 6,7,8,9,10,11,12,13,15
  (0.6–3.7 s each; W=15 took 19.9 s); W=14,16 timed out at 20 s.
  So even the difference-set packet needs width ≥ 17 or a smarter solver.
- Full packet: CP-SAT encoding written (`cpsat353.py`, exact/maxk modes,
  NOSUCC/NOGAPEQ/SATURATED variants) but the first exact run
  (W=6..40, 10 s/W) was aborted before any per-W result printed.
  **No full-packet UNSAT width is certified.**
- Simulated annealing (`anneal353.py`), score = #d-values realized by a
  succ-feasible E pair and a pred-feasible F pair (13 ⇔ realizable):
  plateau at **matched = 8** across W ∈ {24,30,36} (best examples:
  W=24, L=[16,20,22], M=[2,11,12,13,14], R=[2,6,8];
  W=30, L=[22,24,28], M=[13,14,15,16,24], R=[2,4,8]).
  Never reached 9 in ~15 runs × 150k steps. Suggestive of a cap mechanism,
  **not** a proof.

## Proved packet lemmas (Lean core, `Packet353.lean`)
Lean 4.33.1, `-DwarningAsError=true`, exit 0, axioms ⊆
{propext, Classical.choice, Quot.sound}, no sorry/native_decide:
- order forcing step: m₃ ≥ l₁ ⇒ three non-positive L×M pairs
  (hence packet ⇒ m₃<l₁; similarly r₃<m₃, m₅<l₃, m₄<l₂, r₂<m₄ by the
  same ≤2-nonpositive-pairs count on each side);
- successor bound: E edge ⇒ 2m−l ≤ r₃;
- predecessor bound: F edge ⇒ l₁ ≤ 2m−r
  (corollaries: l₁ < 2m₁ using an F edge at m₁; 2m₅−r₃ ≤ l₃ using an
  E edge at m₅ — middle degrees ≥1 each side);
- degree patterns: L/R degrees (5,5,3) or (5,4,4);
  M degrees each side (3,3,3,3,1) or (3,3,3,2,2).

## Mechanism candidates (unproved)
1. **Matched-d cap ≈ 8**: annealing plateau. Candidate mechanism:
   succ-feasible d's and pred-feasible d's live in mostly disjoint ranges
   via 2m−l ≤ r₃ / l₁ ≤ 2m−r plus near-Sidon difference structure
   (13 distinct of 15 differences each side ⇒ M avoids spacings
   l₂−l₁, l₃−l₂, l₃−l₁ and r₂−r₁, r₃−r₂, r₃−r₁ almost entirely).
2. **Both-cuts double count**: Σd and Σd² over E equal those over F
   (same d-set), i.e. degree-weighted position sums/moments match;
   combined with (5,5,3)/(5,4,4) degrees this is two exact equations.
3. **AP forcing**: a degree-5 row reflects all of M into
   R ∪ {0} ∪ (M−W) (9 slots), spacing doubled — collisions with the
   near-Sidon condition are the tension.

## Exact missing implication
Either (a) a uniform bound matched-d ≤ 12 (annealing suggests ≤8) from
succ/pred bounds + near-Sidon differences, **plus** the anchor-edge /
overshoot-exception accounting to transfer packet-UNSAT to the actual
PR41 slot geometry; or (b) an explicit packet (CP-SAT `exact`/`maxk`
at W ≥ 17 is the queued decisive test — encoding ready, unrun),
which would prove the abstract packet insufficient and isolate
divisibility (a ∣ marks) as the needed extra arithmetic.

## Files
- `search353.py` — Z3 encoding + independent packet verifier.
- `cpsat353.py` — CP-SAT encoding (needs `ortools`; exact/maxk, variants).
- `anneal353.py` — annealing, matched-d score.
- `Packet353.lean` — Lean core lemmas above.
No clone/build of erdos-650; no push.
