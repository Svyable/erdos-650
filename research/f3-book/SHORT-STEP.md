# The short-step exclusion and the upper/lower-bound pincer

**Research direction and pincer design: Sven Hardy Benson (Svyable).**
Benson's upper/lower-bound pincer starts from the explicit 17-label obstruction
and works backward from what a smaller Hall obstruction would have to look
like. The upper side is the witness; the lower side is the structural
exclusion of all smaller obstructions. This note advances only the lower side.
It is not a Book proof of the full threshold and does not change the claim
or authorship of the existing case-split verification in PR #135.

## A structural exclusion: every step is at least 3N/10

Fix a strict window (x,x+3N), with x≥1 and integer N≥1. Each label f∈{1,…,N}
has a full row of its multiples in the window. Suppose a collection of q≤16
distinct labels has fewer than q marks in its union. Then every label d in
that collection satisfies 10d≥3N.

Assume 10d<3N. Let on and off count the union marks on and off dℤ.
The anchor row fills all on marks, with at most one step of slack at
each end, so 3N≤(on+1)d. In particular on≥10. Use the charges in
[RATIO-EIGHT.md](RATIO-EIGHT.md): commensurate labels satisfy d∣2f;
noncommensurate labels are injected into distinct off pairs of gap f or 2f,
except for at most one two-hit row (f=N). A pair whose gap is divisible by d
cannot receive such a charge. There are at most floor(2N/d) commensurate
slots, indexed by the positive integer k=2f/d.

- If on≥13, at most two marks are off and c≤10, so q≤10+1+1=12,
  contradicting deficiency. If 11≤on≤12, then c≤8. For off≤4 the
  pair capacity is binomial(off,2); for each off=0,…,4,
  8+binomial(off,2)+1<11+off+1≤q.
- If on=10, there are at most seven commensurate slots. Slot k=1 is
  impossible by the prior quarter-anchor exclusion: if f=d/2 is integral,
  then 4f=2d<N because 10d<3N. Thus c≤6. For off≤4,
  6+binomial(off,2)+1<10+off+1≤q.
- The only remaining ledger has on=10, off=5, q=16. If slot k=3 is present,
  its row has at least six hits: 3N/f>20/3 and the hit count h satisfies
  h+1≥3N/f. Alternate indices give at least three off marks in the same
  residue class d/2 modulo d (integrality of f requires d even).
  These void at least three of the ten pairs, giving q≤6+7+1=14.
  If slot 3 is absent but slot 5 is present, c≤5 and the latter row has
  at least four hits since 3N/f>4. Its two same-residue off marks void
  at least one pair, giving q≤5+9+1=15. If neither is present, c≤4 and
  q≤4+10+1=15.

All options contradict deficiency. Hence 10d≥3N.

**Boundary control.** At N=10, x=d=3, the open interval (3,33) has exactly
nine anchor hits. The strict assumption 10d<3N really is needed to force
ten anchor hits; the proof has not excluded equality.

**Lean scope.** RatioEight.lean checks the arithmetic contradiction
`no_deficient_short_step_ledger`, the hit bounds `odd_slot_hits`, and gap exclusion
`anchor_gap_not_charge`. The full real-window-to-ledger bridge, including
pair-cardinality and residue packing, is written here, not kernel checked.
Combining the written exclusion with the two-eight-hit lemma confines
any remaining step at most N/3 to a *single* anchor in [3N/10,N/3].
The full lower bound also needs the no-heavy-anchor regime, including
mixed packets with long rows. The 17-label witness supplies the upper side;
it does not exclude any 16-label packet.
