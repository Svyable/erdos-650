# Strictness at the sharp sum–difference exponent

Let α = 1/C₃b. For any optimal symmetric weight r, set

    D = r(H(X)+H(Y))/2 + (1−r)H(X+Y) − αH(X−Y).

Here optimal means that this inequality D ≥ 0 holds for all positive
finite laws on integer pairs with distinct differences. The theorem
universal_weight from PR 98 guarantees such a weight. By sharp_exponent
the exponent is the reciprocal of the real finite-set constant.

For every such r and every such law of positive entropy, D > 0.
In particular, since the maximum dominates the weighted mean, no
such finite law realizes the sharp entropy ratio. This result concerns
the indicated entropy formulation. It does not determine C₃b or assert
a uniform gap independent of the law.

If i has largest difference and j has a different sum, then

    D ≥ exp(−30) pᵢ⁴ pⱼ².

Insert a point of sum xⱼ+yⱼ keeping either xᵢ or yᵢ so its difference
exceeds the old maximum. Put A = −log pᵢ, B = −log pⱼ, L = 30+4A+2B
and give the new point unnormalized mass t = exp(−L). After doubling,
the source gains 2αtL. Old projected terms cannot increase before
normalization. New projected terms cost at most t[r(L+A)+2(1−r)B].
Normalization costs at most 4t. Since L+A−2B ≥ 0, the projected
cost increases with r. Substituting r ≤ 0.86634 from WeightWindow
and α ≥ 6/11 leaves at least 2t after normalization. Divide by two.

For constant sum both coordinates determine the difference, so
D = (r−α)H(X−Y) > 0 by r > 0.61488 and α < 3/5.

EntropyGap, KakeyaDual and WeightWindow are unchanged from PR 98
(commit 617f2aed6caa19e9068c280134e3d4fed4986bf8), incorporating
PR 97. StrictWeight adapts the insertion calculation to a fixed
supporting weight. No historical priority claim.
