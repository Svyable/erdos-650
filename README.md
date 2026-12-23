# Erdős Problem 650: matching integers to distinct multiples

**Label (root package below): unconditional classical formalization
(port + bridge + corollaries) — not novel mathematics, not a novel
resolution, not conditional, not a reduction.** Registry-formalization
rows only. This label scopes the original open-2N package; it does not
describe the whole repository.

**Open-3N variant (`research/`):** separate lane. `f₃(13) = 13` is proved
unconditionally in Lean (`Erdos650ThirteenClosure.f3_thirteen`,
[research/f3-thirteen-closure/](research/f3-thirteen-closure/); `PURE`
kernel, priority provisional / prior-art audit separate, no priority
claim). The first-failure threshold was assembled 2026-12-20:
`KernelClosure.first_failure : IsLeast {m | f3 m < m} 17` — all 26 donor
cases plus lower ranks in one pinned CI workspace, 174 declarations
axiom-audited, standard axioms only (PRs #135/#148; see
[research/f3-kernel-trees/CLOSURE-MAP.md](research/f3-kernel-trees/CLOSURE-MAP.md)).
Exact label: open-3N variant result, not the original 2N problem; standalone
archival replay from the preserved source archive is the remaining
certification step, and any Palomar/package submission is Sven's decision.

For `A ⊆ {1,…,N}` with `|A| = m`, let `f(m)` be the largest `r` such that
every interval in `[1,∞)` of length `2N` contains `r` distinct integers,
each divisible by a distinct element of `A` (definition and statements
verbatim from google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/650.lean`, main `9c07ad10`, fetched
2026-12-11). This package proves, in Lean 4 / Mathlib `v4.28.0` (pinned to the source formalization's toolchain; the port does not elaborate under v4.35.0-rc2 — see PORT-CHANGES.md):

| Theorem | Statement | Source |
|---|---|---|
| `Erdos650.erdos_650.parts.i` | `f m = min m ⌈2√m⌉₊` | van Doorn–Li–Tang [VLT26], arXiv:2603.28636 |
| `Erdos650.erdos_650.parts.ii` | `¬ ∀ m, (f m : ℝ) ≤ √m` | corollary at `m = 2` |
| `Erdos650.erdos_650.variants.erdos_selfridge` | `f (m^2) ≤ 2m` | Erdős–Selfridge [Er78]/[Er86c]; corollary of the formula |

Not claimed: `erdos_650.variants.erdos_suranyi` (`√m ≤ f m`), already
registered as PALOMAR-2026-12-04-000087. A full Palomar registry scan
2026-12-11 (2,577 entries) found no entry for the three theorems above;
`parts.i` is `formal_proof`-linked in formal-conjectures to the source
formalization ported here, `parts.ii` and `erdos_selfridge` are unlinked
`sorry`s there.

## Provenance

`Solution/Port.lean` is Wouter van Doorn's Lean formalization of the exact
formula (obtained with Aristotle, Harmonic), copied from
[Woett/Lean-files `ErdosProblem650.lean`](https://github.com/Woett/Lean-files/blob/main/ErdosProblem650.lean)
(fetched 2026-12-11; header records Lean v4.28.0) with full attribution.
That repository carries no license file (checked 2026-12-11); the original
authors retain all rights in the ported file. Port changes are listed in
`PORT-CHANGES.md`.

The ported definition `erdos_f` (positive `A`, interval length `2·max A`,
any real offset, integer `b`) differs from the formal-conjectures `f`
(`A ⊆ {1,…,N}`, length `2N`, offset `≥ 1`, natural `b`). `Solution.lean`
proves they agree (`f_eq_erdos_f`): forward by `N = max A`; backward by
periodicity of the matching property with period `∏ a ∈ A`, shifting the
offset up to `≥ 1` and the matching back down. The three registered
theorems are then the ported formula and its corollaries.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit for the three theorems
```

CI builds both modules and requires the three theorems to depend only on
`propext`, `Classical.choice`, `Quot.sound`, with no `sorry` in the
solution path (`Challenge.lean` carries the comparator `sorry`s by design).

Submission to Palomar and any upstream formal-conjectures PR are Sven's
per-action decisions; nothing here has been submitted.

Bridge naming: `Erdos650.max_element_equiv` is the named form of
`admissible_eq` (fc `N`-interval formulation = ported `2 * max A`
formulation). No new claim for the root package; its classical port
label and the source license flag above are unchanged (the open-3N
lane above is separate).
