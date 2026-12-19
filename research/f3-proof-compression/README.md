# Shadow templates for equal-step leaves

Status: research diagnostic plus one Lean bridge. No profile is discharged
here and no coverage claim is made. The production generator, replay and
dispatcher are untouched.

## Lean (`research/f3-sixteen-coverage/TemplateShadow.lean`)

* `RowCert.refutes_shadow`: a checked `RowCert` (row references, multipliers,
  verdict; no equations) refutes every `ShadowRealizes` of its rows.
* `Template`, `Template.ok`, `Template.hits`, `Template.mirrorHits`: decidable
  checks. A hit is an increasing (or, for the mirror, decreasing) list of
  packet marks that sends every template row into the packet.
* `Model.reject_hit`, `Model.reject_mirrorHit`: a hit rules out the packet.
  Injectivity of rows comes from the order of the embedding, so the caller
  supplies no distinctness proof. The mirror goes through
  `Model.mirrorShadow`; the certificate is never read backward.
* `t6`: rows `A=(0,2,4)`, `M=(1,2,3;2,3,4)`, `E=(1,3,5)` on six ranks,
  certificate `M.eq₁ + M.eq₃ - A.eq₁ = step E - step A`. This is the same
  identity as `equalStepCert`, now reusable.
* Real instances: `leaf410_refuted` (a ten-row `P15_4_10_0` leaf,
  embedding `[1,3,5,8,10,12]`) and `leaf3110_refuted` (a six-row
  `P15_3_11_0` leaf, `[1,2,7,10,12,13]`), plus both reflections through
  `reject_mirrorHit`.
* Negative controls: missing row, missing endpoint (five ranks), a rank
  outside the packet, wrong sign, no distinctness witness, equal steps of
  one row, and the wrong orientation all fail to check.

`RankShadows.lean` now imports `RankLifting` instead of defining its own
`Block.reindex`, so it can be imported together with `RowCertificates`.

## Census

`gen_dump.py` is `gen.py` with a JSONL hook for exact leaves. The two dumps
below were run locally without scipy, so no LP leaf fired and only exact
gap and sign leaves were recorded; 240 s each.

| profile | gap leaves | templates |
|---|---|---|
| P15_4_10_0 | 6,789 | 432 |
| P15_3_11_0 | 2,806 | 69 |

`squeeze.py` keeps the rows a leaf uses, compresses their marks by order and
canonicalizes under reflection: 21 templates occur in both profiles.

`tree_match.py` walks saved trees and asks, at each include, whether a
template (or its reflection) embeds. Cuts per tree (T6 hits in brackets):

| tree | leaves | cut nodes | leaves removed |
|---|---|---|---|
| P15_3_9_0 | 62,825 | 4,248 (654) | 4,248 |
| P15_4_9_0 (pending) | 110,194 | 11,708 (2,983) | 11,708 |
| P15_6_11_1 (pending) | 82,501 | 6,940 (1,656) | 6,940 |
| P15_4_8_0 | 332 | 43 (8) | 43 |
| P15_5_9_1 | 188 | 20 (0) | 20 |
| P15_6_9_0 | 63 | 7 (4) | 7 |
| P15_3_13_1 | 14,559 | 22 (0) | 22 |

Every cut lands on a node that is already a leaf, so templates replace leaf
certificates one for one. They do not remove an interior subtree, and so do
not by themselves save a whole representative tree.
