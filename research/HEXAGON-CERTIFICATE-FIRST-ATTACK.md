# Two-regime certificate: first attack

Status: written scalar estimate; repository transfer remains open. No Lean verification claimed.

Source inspiration: https://hexagonmath.org/api/v1/works/2612.03328v1/source?path=main.tex

Let g be nonnegative measurable, K >= 0, v >= 1, R >= 2v. Assume g(t) <= K min(v|t|, v^2 t^2 exp(v|t|-R)). Put T=R/(2v) >= 1. On |t| <= T, sinh(pi |t|) >= pi |t| gives pi g(t)/sinh(pi t)^2 <= K v^2 exp(-R/2)/pi. Integrating gives K v R exp(-R/2)/pi <= (4/pi) K v exp(-R/4), since R exp(-R/4) <= 4. On |t| >= T, sinh(pi |t|) >= exp(pi |t|)/4, giving an integral bound 32 pi K v exp(-2 pi T)(T/(2 pi)+1/(4 pi^2)). Since T >= 1, T exp(-pi T) <= 1, this is <= 20 K v exp(-pi T). Both terms are bounded by 22 K v exp(-R/(4v)). Define the integrand at zero to be zero; this does not change the integral. Thus C=22 suffices. This is a written proof, not a kernel certificate.

## Transfer gate

Define a finite probability simplex relaxation and prove weak duality first. A candidate entropy certificate must hold on every realizable projection law, not just sampled laws. Reject any claimed improvement without a strict comparison to the current tracked endpoint.

## Acceptance

Formalize the scalar estimate independently; do not add axioms or sorry. Require exact-head compiler and axiom verification before promoting status. No source theorem or open problem is claimed solved.
