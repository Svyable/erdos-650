# Open 3N: does the minimal Hall obstruction explain the threshold 17?

**Verdict: EXACT WALL.** The minimal-obstruction invariant (every mark has at
least two owners; the family is matching-critical) is true of the 17-label
witness but does no work on the hard 16-label profiles. What does the work is a
different split: *pure* labels (exactly three multiples, one per band) against
*long* labels (four or more). The pure half already has a written proof that
stops exactly at 17. The missing implication is that long labels never occur in
a minimal obstruction of size at most 16.

Scope: the strict open-3N variant only, not the solved original 2N theorem.
Nothing here touches #135, #137 or #141, and nothing here is a proof of
`f₃(16) = 16` or of the first failure. No new Lean declaration; no priority,
registry or upstream claim.

## Target, with quantifiers

For `N ≥ 1`, `S ⊆ {1,…,N}` with `max S = N`, and real `x ≥ 1`, let
`G(S) = {n ∈ ℕ : x < n < x + 3N, ∃ a ∈ S, a ∣ n}`. `S` is a *minimal
obstruction* if `|G(S)| < |S|` and every proper subfamily satisfies Hall's
condition in the same window. The target is

    ∀ q ≤ 16, there is no minimal obstruction with |S| = q,

which, with the #45 witness, gives `IsLeast {m | f3 m < m} 17`. A minimal
obstruction has `|G(S)| = |S| − 1`. A first failure can be taken with
`N = max S`, since shrinking the window only shrinks neighbourhoods.

Split it in two:

- **(P) pure exclusion.** If every label of a minimal obstruction with
  `q ≤ 16` has exactly three multiples in the window (aligned `a = N` allowed),
  contradiction. Written proof plus a finite Lean core candidate in
  [`f3-pure-three-threshold`](../f3-pure-three-threshold/README.md). It reduces
  to: `q` cells of `L × R` with injective differences and sums in `T` need
  `|L| + |T| + |R| ≥ q`. Hall-criticality is not used anywhere in it.
- **(W) long-label exclusion: the wall.** If `S` is a minimal obstruction with
  `q ≤ 16`, every `a ∈ S` has at most three multiples in `(x, x + 3N)`.

`(P) ∧ (W)` closes the lower side. Neither is kernel-checked end to end today:
(P) is a written argument with a finite core awaiting its own CI, and (W) is
open.

## Why 17 escapes

`witness_structure.py` checks the #45 witness exactly (`N = 1811`):

- all 17 labels are pure: one multiple in each band `(x, x+N]`,
  `(x+N, x+2N]`, `(x+2N, x+3N)`; band counts `(6,4,6)`;
- the right band is the left band shifted by 3172, and the left band is
  `30·{30,36,37,38,44,45}`;
- the 17 labels are 17 cells of `L × R` with only **4** distinct sums
  (the middle marks, doubled) and **17** distinct differences (twice the label);
- every mark has 2 to 5 owners, and deleting any one label leaves a perfect
  16-matching (matching-critical).

So 17 is where the sum–difference inequality of (P) first fails:
`|L| + |T| + |R| = 6 + 4 + 6 = 16 < 17`. The witness has no long label, and the
solver finds no long label in any 17-label obstruction it could decide (below).

## The invariant on the two hard 4_11 profiles

`P15_4_11_0` and `P15_4_11_1` are the band profile `(4,7,4)`: 16 labels on 15
marks, loose and strict (aligned). The PR51 full-menu model
(`f3-first-failure/full_menu.py`) already asserts degree two in its base; the
owner-dual cuts (`strengthen.py --dual`) are matching-criticality on mark sets.
`dichotomy.py` adds two switches: delete degree two (`nodeg`), or add owner cuts
on all mark sets of size 2 to 4 (`dual4`). External z3 runs, 4 cores:

| Profile, case | no minimality | degree two (base) | + owner cuts ≤ 4 |
|---|---|---|---|
| loose, anchor + top spans, flags 01 | unsat 57 s | unsat 64 s | unsat 76 s |
| loose, anchor + top spans, flags 00 | | unsat 277 s | unsat 335 s |
| loose, pure only | unsat 20 s | unsat 37 s | |
| loose, some long label | unsat 135 s | unsat 137 s | |
| strict, pure only | unsat 3.2 s | unsat 0.2 s | |
| strict, some long label | unsat 6.1 s | unsat 3.4 s | |

Times are from `suite.log` (one run of `dichotomy.py --suite`); an earlier
independent run gave the same answers within a few seconds.
With 180 s limits, flags 00 returned unknown in all of `nodeg`, `base`,
`dual2`, `dual4`. The minimality cuts never turn an unknown into unsat and do
not even save time. They are not the explanation, by the standard set for this
lane. The pure/long split closes both profiles without any minimality.

At 17 labels (`sweep17-long.log`, 90 s per profile, all 47 PR51 profiles,
degree two on, at least one long label forced, i.e. `dichotomy.py Q L M R A base long 90000` for every profile of `full_menu.profiles(17)`): 26 unsat, 21 unknown, **0 sat**.
`(17,6,4,6)` with pure labels only is sat (the witness pattern); with a long
label forced it is unsat (65 s, 87 s without degree two).

## General window kN (stated, not tested)

Same quantifiers with `(x, x + kN)`, `k ≥ 2`. The minimal-obstruction facts are
pure bipartite-graph facts and hold for every `k`: `|G(S)| = |S| − 1`, every
mark has at least two owners, and every mark set `T` has at least `|T| + 1`
owners. Because they ignore the window, they cannot by themselves tell `3N` from
`4N` or `5N`; on the 3N profiles above they carry no weight.

The split does generalize. Each half-open band `(x+iN, x+(i+1)N]`, `i < k−1`,
holds at least one multiple of every `a ≤ N`, and the last open band misses only
`a = N` when `N ∣ x`. So a label is *pure* when it has exactly `k` multiples,
one per band (a `k`-term progression across the `k` bands), and *long* when it
has more; a long label again has two consecutive multiples inside one band.
The pure half becomes: `q` progressions of distinct steps across `k` bands need
at least `q` marks. Its 3N proof crosses cells of first band × last band with
sums in the middle band; for `k ≥ 4` each label meets `k − 2` middle bands,
which adds constraints, so the same crossing method should apply but the
inequality and the threshold value change. No 4N or 5N threshold, witness or
literature check is attempted here; 3N stays the target.

## First missing implication

(W). A useful sharper form for a Lean target: in the PR51 full-menu model with
`q ≤ 16`, a selected label owning four or more marks is impossible. The
evidence suggests (W) does not need Hall-minimality at all, only deficiency
`q` labels on `q − 1` marks plus the arithmetic of full menus. A proof that
charges long labels to same-band consecutive pairs (a long label always has two
consecutive multiples inside one band) while pure labels keep the
sum–difference charge of (P) is the natural shape; it has not been carried out.

## Replay

    python3 research/f3-book-dichotomy/witness_structure.py      # exact, no solver
    python3 -O research/f3-book-dichotomy/witness_structure.py
    # z3 (pip install z3-solver; symlink its libz3.so as libz3.so.4 on LD_LIBRARY_PATH)
    python3 research/f3-book-dichotomy/dichotomy.py --suite      # suite.log
    python3 research/f3-book-dichotomy/dichotomy.py 16 4 7 4 0 nodeg long 600000

A solver `unsat` is not a kernel certificate. Axiom audit: not applicable, this
directory adds no Lean. The z3 runs used z3-solver 5.5.0 from PyPI.
