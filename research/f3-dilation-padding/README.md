# f3 dilation/padding: `f3 16 = 16` implies every smaller `f3 m = m`

**Label: conditional implication, Lean-certified. `f3 16 = 16` is the
hypothesis, not proved here. No novelty, registry, or upstream claim.**

## Verdict

Yes — under every exact `f3` definition on main, and in fact uniformly:

```lean
theorem Erdos650Dilation.good_downward {M m : ℕ} (hm : m ≤ M)
    (hM : Erdos650Three.Good M M) : Erdos650Three.Good m m

theorem Erdos650Dilation.f3_eq_of_le_sixteen_of_f3_sixteen
    (h : Erdos650Three.f3 16 = 16) {m : ℕ} (hm : m ≤ 16) :
    Erdos650Three.f3 m = m
```

plus the same implication for `Erdos650.f3` (inline form,
`research/f3/F3Nine.lean`) and for `Erdos650Ten.fScale 3`
(`research/f3-two-cut/TenHall.lean`). The three definitions are proved
equal in `DilationPadding.lean` (`erdos650_f3_eq`, `fScale_three_eq`), so
the campaign may climb to 16 directly: every `m ≤ 16` comes for free.
Equivalently, perfectness at any size `M` gives perfectness at all
smaller sizes; a failure at some `m` would propagate upward to all
`M ≥ m`.

## Why padding alone fails, and dilation repairs it

Naive padding has two defects (both falsified explicitly in
`check_dilation.py`):

1. **No room.** Given `A ⊆ [1,N]`, `|A| = m < M`, there may be no spare
   labels inside `[1,N]` (e.g. `A = {1,2}`, `N = 2`, `M = 16` needs 14).
2. **Window blow-up.** Enlarging `N` to make room widens the window from
   `(x, x+3N)` to `(x, x+3N')`; an arbitrary perfect matching of the
   padded set need not restrict into the original window
   (padded `{2,3,4}`, `N' = 4`, matching `2 ↦ 12` escapes `(1,7)`).

Dilating first fixes both. Dilate labels by `D = M` (`a ↦ M*a`), pad
inside `[1, M*N]` — room exists because `M*N ≥ M`, using `N ≥ 1`, which
holds since `m ≥ 1` makes `A` a nonempty subset of `[1,N]` (the `m = 0`
case is trivial) — and apply `Good M M` at the dilated offset `M*x` with
window `(M*x, M*x + 3*(M*N))`. The label map `Fin M → A'` is injective
into an `M`-element set, hence hits every dilated label `M*a`. Its
matched value `b'` is divisible by `M*a`, in particular by `M`, so
`b' = M*b` with `a ∣ b`; dividing the strict inequalities by `M > 0`
gives `x < b < x + 3*N`. Padding labels are discarded; injectivity of
the restricted values is inherited from the big matching. Strict
endpoints are preserved exactly (`D*b = D*x ↔ b = x`), so openness of
the window is not an issue.

The step `f3 M = M → Good M M` uses attainment of the supremum in `ℕ`:
the admissible set is nonempty (`Good M 0`) and bounded (`Good M r →
r ≤ M` by injectivity into `A`), so `Nat.sSup_mem` applies.

## Files

- `DilationPadding.lean` — self-contained Lean core: the three exact
  definitions copied verbatim, their equality, `good_downward`, and the
  `16` corollaries for each definition. `#print axioms` at the end.
- `check_dilation.py` — positive controls (442 instances, 138,503
  perfect matchings of dilated+padded sets enumerated, every one
  restricts validly — the proof must survive the arbitrary matching
  `Good M M` hands back) and falsifiers for the naive transports
  (no-room padding, window blow-up, unscaled offset, `N = 0` room
  failure, endpoint strictness, `r > m` pigeonhole). Explicit guards,
  so it also bites under `python3 -O`.
- `replay.sh` / `audit_axioms.py` — exact-head replay against pinned
  Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`
  (Lean `v4.35.0-rc2`, same pin as `f3-eleven-pairs`), axiom audit
  (standard three only), `sorry` grep, checker both modes.

## Replay

```bash
F3_DILATION_MATHLIB=/absolute/path/to/pinned/mathlib \
  bash research/f3-dilation-padding/replay.sh
```
