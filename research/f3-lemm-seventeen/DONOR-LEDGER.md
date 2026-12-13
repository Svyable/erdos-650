# Donor / hypothesis ledger (2026-12-13)

- Lemm (2015), https://arxiv.org/abs/1404.3745 : seven-point support imported as
  mathematical data; its radix-seven square and selected subfamily are
  independently checked. Entropy/type-class existence is a literature input
  for the written asymptotic upper bound, not a Lean theorem in this branch.
- Green–Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*,
  Proposition 4.1, https://pmc.ncbi.nlm.nih.gov/articles/PMC6528801/ :
  prior progression-to-prime-multiple transfer. Our finite CRT construction
  uses arbitrary positive labels rather than primes and the strict Hall
  matching specification. No claim of novelty for the general CRT idea.
- Concurrent PR #45, head a45bdcd31931bab03cc69b0ce0b1be0f817febcb:
  reports locally verified f3(17)<=16 and upper bounds for 18–20 from a
  different donor. Its exact-head CI was queued when inspected. This PR
  independently gives a compact concrete scale N=1811 and integer origin,
  and the uniform Lemm donor transfer. Do not count the identical 17-bound
  as two distinct mathematical results.
- Tao's optimization catalogue, https://teorth.github.io/optimizationproblems/ :
  lists the Dec 12 Eriksson claim C_3b<=1002539/550576 as **unverified**
  (https://airr.science/papers/ARR-2026-475Q9MVKSK8HXS82/versions/v1/).
  Dec 10 Iqbal claim C_3b<=122/67 is likewise listed as unverified.
  If the entropy inequality on arbitrary integer-valued random pairs is
  independently certified, Hall transport upgrades the lower exponent
  from 6/11 to 550576/1002539 (~0.549181628). This is CONDITIONAL on
  the donor; certificate arithmetic alone does not license the probability
  space, coupling, non-Shannon inequalities, or full entropy theorem.
  Catalogue also lists an independently replayed 1.77898884 lower-bound
  certificate; finite donor extraction can sharpen the upper exponent to
  slightly below 0.5621171, but that donor has not been imported here.

No upstream PR, Palomar entry or merge. The finite explicit counterexample
does not depend on any of the asymptotic or unverified inputs.
