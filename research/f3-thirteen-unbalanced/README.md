# Unbalanced reflection profiles for the open-3N Erdős 650 variant

Base: Svyable/erdos-650 #32 at `1f49e2559c861397bcd73cceaf3e182f2b366d4c`.
The balanced (4,4,4) lane in #33 is independent and untouched here.

Model: twelve strictly ordered integer coordinates, split into consecutive
strips (L,M,R). Take every left and right cut edge, and complete it by reflection
through its middle endpoint using Geometry.succ or Geometry.pred. If its other
outer endpoint is present, Geometry.forward or Geometry.backward makes it an
edge of the opposite cut. Keep the union of the resulting AP triples, recording
the ones with at least one outer endpoint. This is the same construction as
RankModel in #33, parametrized by the strip sizes.

In each center row, the chosen left indices strictly increase and the right
indices strictly decrease. If both endpoints of an earlier-row triple are at
least their counterparts in a later row, its midpoint cannot be smaller; such
pairs are forbidden. Left and right totals are exactly thirteen because the
triples recover precisely the actual cut edges and one reflection is possible
for each edge. Consecutive outer-to-middle edges have distinct differences
within each cut. Zero-edge rows on either cut are allowed by the checker.

The independent integer replay rules out every (3,5,4) rank pattern by an
adjacent coordinate equality or an equal pair of distinct left-cut differences.
It examines 7,987 patterns. The (4,5,3) case is the reverse reflection and has the
same count. No (3,6,3) pattern satisfies compatibility and the exact edge counts.

Lean checks every one of the 116 local linear identities; it does not yet check
the global enumeration or f3(13). The (3,5,4) coordinate-to-rank
adapter is separately proved in `UnbalancedRankModel.lean`. The declaration
`actual_unbalanced_packet` checks the ordered coordinates, enumerator membership,
exact left/right counts, intra-cut gap injectivity, and cross-row compatibility.
It uses the balanced #33 model and its count adapter specialized to (3,5,4). In certificates that conclude equal left differences, the verifier
separately checks that the two edges really occur in each covered pattern.

## Reproduce

With Lean 4.33.1 and Mathlib at commit
`0df444a360eaa60ab8c11dca51a86af692955474` available:

```sh
lake env lean -DwarningAsError=true /path/to/RegularReflectionCertificates.lean
python3 replay.py
python3 -O replay.py
```

Run the Lean command from the pinned Mathlib checkout. The 116 printed reports
must each be a subset of propext, Classical.choice, Quot.sound. The replay
uses only Python's standard library. The dedicated workflow also builds the
pinned `Extremal` and `Regular` roots and checks the 17 adapter reports. The original open-2N problem is not
addressed by this branch.
