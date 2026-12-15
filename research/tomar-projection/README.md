# A higher uniform open-window matching exponent

Let `f3(m)` be the guaranteed matching rank in a strict open interval of length
`3N`, with the original declarations in the adjacent research package. The
target is `(2m−1)^a ≤ f3(m)` for every `m ≥ 2`, and the same inequality at every
width at least three. Here
`a = 2619096017836492522862695316182077572 / 4785864240814563464816432634036471899`,
about 0.5472566471, strictly greater than the previously used `6/11`.

The signed equivalence in PR #87 converts a bound on the difference projection
of an arbitrary finite set of integer pairs into an all-size matching bound
with no prefactor. PR #91 provides the width rank and its monotonicity. The
new core is reusable for any positive exponent and any future proof of the
finite-set premise.

The numerical donor is Tejasvi Singh Tomar, *Certified upper bounds for two
sum-difference exponents*, [DOI 10.5281/zenodo.23716680](https://doi.org/10.5281/zenodo.23716680).
The [pinned v4 source](https://github.com/tejasvi/sum-difference-exponents/tree/9b39a721f25575058605ae71e6697f53fb161cfe/lean)
is Apache-2.0 and credits Logan J. Kleinwaks in its NOTICE. This contribution
imports the original source at that pin; it does not redistribute it.
The concrete input is the semantic finite-set theorem
`EntropyBounds.GlueG.Certs.CL3B6SC.set_ineq'`, not a numerical certificate alone.

## Replay

Install elan, then run `bash research/tomar-projection/replay.sh` from the
repository root. The script fetches the exact donor commit into a temporary
directory and verifies the Lean 4.35.0-rc3 and Mathlib pins. It then builds the
actual donor closure and both new modules, and checks the eight named axiom
reports. The immutable donor build tolerates its existing linter warnings;
all locally authored modules still build with warnings treated as errors.
The donor theorem and final composition must pass the same standard-axiom audit.
The separate local 4.33.1 run compiled the reusable transfer and
checked the concrete composition against the donor's type as a theorem
premise; it did not independently rebuild the native donor.

This is a transfer of an existing bound, not a new Katz–Tao record, not an exact
optimal exponent, and not a determination of the first failing matching size.
