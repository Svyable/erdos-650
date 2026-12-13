# Explicit open-`3N` counterexamples

This package proves, with the repository's unchanged `Erdos650Three.Good`
and `Erdos650Three.f3` definitions,

```lean
Erdos650Three.f3_seventeen_le_sixteen : f3 17 ≤ 16
Erdos650Three.f3_eighteen_le_seventeen : f3 18 ≤ 17
Erdos650Three.f3_nineteen_le_eighteen : f3 19 ≤ 18
Erdos650Three.f3_twenty_le_nineteen : f3 20 ≤ 19
```

These are upper bounds, not claims that the exact values are known. They
disprove perfect matching for all sizes in the open-`3N` variant; they do not
change the original length-`2N` Erdős #650 or any smaller-size lower bound.

## Construction

For each pair `(w,v)` in the small table, put `d = 2w+v`. Let
`Q=63!`, `M=190Q+1`, and `N=M+63Q`. The labels are `M+Qd`.
The codes are distinct. A common prime divisor of two labels would divide
their difference and hence divide `Q`, but every label is 1 modulo `Q`.
The Chinese remainder theorem gives a common positive centre `X>M` with
`X ≡ 2Qw (mod M+Qd)` for every pair.

The only multiples of that label in `(X-M, X-M+3N)` are
`X-2Qw`, `X+M+Qv`, and `X+2M+2Q(w+v)`. The 17-row table has
6 first coordinates, 4 second coordinates and 6 sums, hence at most
16 marks in all. The argument uses integer endpoints within the exact
real-endpoint specification. The replay independently constructs an endpoint,
finds the full menus by quotient bounds, and computes bipartite matching
rank. Rank 16 for this one witness does not give a universal lower bound.

## Prior art and scope

Van Doorn, Li and Tang, [arXiv:2603.28636](https://arxiv.org/abs/2603.28636),
solve the length-`2N` problem and extend their extremal construction to
lengths `cN`, `2≤c<3`. Their published rectangle has distinct third
multiples at length `3N`; it is not this construction. Green and Ruzsa,
[On the arithmetic Kakeya conjecture, §4, Proposition 4.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC6528801/),
already give the broader progression-to-prime-multiple transfer. We make
no novelty claim for sublinearity, the CRT transfer idea, or the original
problem. This package supplies small explicit certificates for the exact
open-window matching spec. The smallest possible deficient size is not
established here.

## Reproduction

```sh
cd research/f3-crt-counterexample
lake exe cache get
lake build
lake env lean -DwarningAsError=true FinalGadgets.lean
python3 replay.py
python3 -O replay.py
```

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
The finite tables use ordinary kernel-checked `decide`.

## General extension

The second layer proves two statements for all sizes, independent of
enumeration beyond finite base fixtures:

- `Erdos650Three.f3_lt_of_ge_seventeen`: every m≥17 fails guaranteed
  full matching, by a dilation of the 17-label instance and a counting
  bound for added labels.
- `Erdos650Three.kit_comparison`: K(m)−3≤f3(m)≤3K(m), with natural
  subtraction on the left. K is the minimum size of a three-term
  progression kit with m distinct positive differences. The upper
  proof lifts arbitrary kits by CRT. The lower proof uses the actual
  real open-window geometry and Hall with dummy marks.

See [the proof](GENERALIZED.md) and [the ten route dispositions](ATTACKS.md).
