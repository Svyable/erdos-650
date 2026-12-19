# Shorter Lean replay by reuse of containing colour families

A colour leaf needs a set of independent families covering its live vertices,
not a particular colouring. If a family is contained in another family
already in the certificate, keep the containing family and redirect every
reference to it. The redirection uses exact vertex masks, not cardinality
or a similarity hash. No enlarged family is invented. The checker still
checks independence, coverage, and the family-count bound. If two
references merge in one leaf, the repeated index can be removed.

Enable with `F3_FAMILY_SHADOW=1` on the same JSON input, with a fresh
`F3_WORK` if using resumable replay. The input format and Lean checker
are unchanged. The resume fingerprint includes the new option.

| Input | Stored colour families | Pairs within stored families |
| --- | ---: | ---: |
| P15_2_11_0 | 2,932 → 661 | 441,867 → 167,701 |
| P15_2_12_0 | 2,944 → 711 | 412,718 → 163,168 |
| P15_3_13_1 | 17,135 → 2,558 | 1,160,542 → 314,919 |
| P15_4_8_0 | 323 → 78 | 26,518 → 11,923 |
| P15_6_11_1 | 5,283 → 617 | 314,611 → 71,096 |

These are exact reductions in the independent-family checking workload, not
end-to-end timings or fewer search nodes. P15_3_13_1 family check shards fall
from 134 to 20 at 128 families per shard.

`FamilyShadowControl.lean` proves cover preservation for any containing
mask. The actual kernel rejects both a missing live vertex and an equal-size
replacement with the wrong vertices. The Python exporter passed 1,004
controls under `python -O`. P15_4_8_0 replayed with compression through All;
its proof and the new Lean controls passed the 12-required, 36-audited
standard-axiom check on Lean v4.33.1 / Mathlib 0df444a.

The priority workflow uses this option for the archived strict donor on the
exact PR head. No entire rung is certified by this workflow.
