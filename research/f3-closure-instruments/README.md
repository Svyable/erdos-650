# Sixteen-label closure instruments

At #135 head `8a8c0b99b34ea0607275e7d1882b64d055aac909`, the rank-15 matrix lists 19 donor labels. The standalone proof reproduces the planner's arithmetic: 182 profile triples, 11 uncovered profile obligations, seven independent representative jobs. All seven labels would exhaust the checklist. Deleting `P15_4_11_0` from that plan leaves exactly that profile uncovered; claiming an empty checklist with that mutation is rejected by Lean.

`all_profiles_sound` requires separate terms proving the arithmetic cases, the listed donors, and sound reflection for the target predicate. A planned label or raw tree is not any of those proof terms. The connection to the exact target coverage module still needs replay alongside the actual donors.

Use the assembler's Lean 4.33.1: `lean -DwarningAsError=true -o Rank15CoverageInstrument.olean Rank15CoverageInstrument.lean && LEAN_PATH=. leanchecker Rank15CoverageInstrument`. Both passed and the listed declarations use only standard axioms.

`raw-staging.patch` is opt-in, applies to #135's pinned workflow, and was not applied here so it cannot launch duplicate jobs. It lets a raw artifact go through the existing common replay after binding its provenance to the profile and checker tools and verifying the checksum. This is input staging only. Shell syntax passed, a synthetic raw artifact staged correctly, and independently changing the profile or the content was rejected. Add live matrix rows only after the expected raw artifacts are available. Then require the existing warning-fatal proof replay, axiom audit, and final missing-import controls. No actual self-mirror artifact receipt was verified here.
