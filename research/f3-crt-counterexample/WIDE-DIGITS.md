# Integer-width digit obstructions

For every integer c >= 1 and radix q >= 1, there are q^c distinct labels
in [1,N] whose multiples in a strict open interval of length cN are
contained in at most c*q^(c-1) integer marks. Thus q>c refutes full
matching at that size, and setting q=c+1 gives a finite upper bound on
the first failing size at every positive integer width. Integer starts
suffice for a counterexample to a statement over all real starts. If
one defines N to be the maximum label, shrink the window at its right
endpoint; this cannot introduce matches.

The q-ary label code is D(t)=sum_r q^r t_r. Give that label the CRT
offset -Q P(t), where P(t)=sum_r r q^r t_r and Q is a factorial stride.
The j-th band has point X+jM+Q(jD(t)-P(t)), so changing digit j has
no effect on that band. This is why at most q^(c-1) points appear there.
The chosen window cuts off all terms with j<0 or j>=c.

This extends the repo's existing progression-to-multiples CRT adapter;
see GENERALIZED.md for attribution to the progression-kit literature.
No historical priority claim. The first-failure sizes at widths 3, 4
and 5 are not determined here. In particular, the c=3 instance does
not supersede the existing smaller 17-label obstruction.

Replay: `lake build WideDigitObstruction` followed by
`lake env lean -DwarningAsError=true WideDigitObstruction.lean`.

## Smaller witnesses and real widths

`AffineWidth.lean` checks actual affine projection images, not just
coordinate-deletion bounds. The four-band kit has 65 labels and band
sizes 17, 17, 18, 12. The five-band kit has 261 labels and band sizes
47, 61, 48, 50, 54. The kernel checks the label counts and the sums
64 and 260; different bands need not be disjoint for the cover argument.

For each real multiplier w < c+1, choose the stride origin M large enough
relative to the positive gap c+1-w. The same finite table then covers
every eligible multiple in a strict wN window. The window is allowed
to depend on w. The CRT origin is kept symbolic, not computed as part
of the certificate. The examples bound the first failure by 65 for
4 ≤ w < 5 and by 261 for 5 ≤ w < 6; neither establishes a minimum.
In particular this is not a closure of the separate 3N threshold.

Replay: `lake build AffineWidth`, then
`lake env lean -DwarningAsError=true AffineWidth.lean`.
