# Open-3N f₃ preservation + archival replay record (2026-12-22)

**Exact label:** open-3N variant, `KernelClosure.first_failure :
IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17`. Not the original
Erdős 650 open-2N statement. No Palomar/upstream submission; that is
Sven Hardy Benson's per-action decision.

## Preservation (expiry risk closed locally)

On 2026-12-22, before the 2026-12-27 expiry, every artifact of assembly
run 50579422593 (26 donors, base-workspace, lower-workspace,
close-sixteen-sources) and the source archive of run 50672883891
(first-failure-lean-sources) was downloaded and preserved in durable
workspace storage (`erdos650-preservation-20261222/zips/`, 30 zips,
3.9 GB). Verification:

- 28/28 zips listed in `research/f3-source-archive/inputs.json` match
  their published SHA-256 digests exactly.
- `FirstFailure.tar.zst` inside the source archive matches its
  published digest
  `caf09f498aa64d0898024d64288ad08e7db34532cce5e9e9e36c4b1d5d21227f`
  (22,757 Lean modules incl. all 26 donors).
- Donor oleans unpack to 26 `P15_*` directories (15 GB) plus the
  lower/base workspaces.

## Archival replay

`.github/workflows/f3-archival-replay.yml` replays standalone from the
preserved artifacts: digest verification against `inputs.json`, unpack
into one workspace, `compose-sixteen.sh` rebuilds `RankedRank15` and
`KernelClosure.first_failure` warning-fatal (`-DwarningAsError=true`)
on Lean v4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`,
deletes each of the 26 donor imports in turn (every deletion must
fail), and audits axioms — standard three only
(`propext`, `Classical.choice`, `Quot.sound`), zero
sorry/admit/native_decide. Replay logs upload with 90-day retention.
Replay PASS 2026-12-22: run 51199875345, archival-replay job 10m58s,
inputs.json verified 28/28 in CI, RankedRank15 rebuilt in 23s, all 26
donor-import negative controls failed as required, and
`'KernelClosure.first_failure' depends on axioms: [propext,
Classical.choice, Quot.sound]`. A local replay from the preserved
zips was started the same day and was IO-thrashing on this VM; the CI
replay is the exact-head record.

## Artifact inventory (SHA-256 of preserved zips)

| artifact | bytes | sha256 |
|---|---:|---|
| base-workspace | 4329065 | `c5fda91bd3fd5192d0f2fc625657787dd6f688b01d8108ed925379eb8eacb0e4` |
| close-sixteen-sources | 13796 | `f9c11242476c7f557de72e6ecaa13a46823639ee3f497bc8083027f3511bd375` |
| donor-P15_2_10_0 | 2137706 | `e8c5df6b0c99a89b37b680afa6a41b77fde2b72498cf8c1ee4b8d7ca7c424a11` |
| donor-P15_2_11_0 | 4799795 | `23b9424d7d0de33116ed1a32eb40f7944248e2b0175a416a5eb146e1b9fd84a3` |
| donor-P15_2_12_0 | 4770903 | `581e82d461ca5bb4e316af8e354469b995655059dd2eafa80ae24aba227579ba` |
| donor-P15_2_13_0 | 1765142 | `9b20975b6de69125a4a866eef21a143c49330fb31b50e13a352ae793ff0f59a6` |
| donor-P15_3_10_0 | 116637880 | `b4536286caaff86df50fc625560edfef90801e81b6274bc8cbf7c84e2c212c10` |
| donor-P15_3_11_0 | 174572462 | `182b81893b784094aafd42a89ab48362440e80c2560174fc61bc449d79cedde5` |
| donor-P15_3_12_0 | 90553211 | `9163ca53c642abceadbf39c60c33d0ab6776f6caab6c8438f72b832e0fe47990` |
| donor-P15_3_13_1 | 13248588 | `231a88d492111c853f0789e342420ac2c9ad92b185282d1887fbe2de9ddcf072` |
| donor-P15_3_9_0 | 17631678 | `b10c8ec5ecd40948cf3bc8594aac84dbbc897cd96349013779bad2228e390f2a` |
| donor-P15_4_10_0 | 360838072 | `65ca10c35a93f7bd0740ccc77db66c949d836bf4efa49df4d304bfce54412223` |
| donor-P15_4_11_0 | 811555809 | `f5e8e472ecfa565e30392ef6520434784a5cb383e6ae00c161d08a5e2e43e7c9` |
| donor-P15_4_11_1 | 658004226 | `8aab0712877988e4bade8e12c035062eaf55324371597714c95aad5260af1706` |
| donor-P15_4_12_1 | 371222412 | `b1a9b9d3c4beabfc7c6600fc0b053245f5153e2220f3c63c917c973823584c96` |
| donor-P15_4_13_1 | 5416297 | `fe062c08617c460ccc120b3ebec9b236be8703f3c8d0767eb39780cf01751f8e` |
| donor-P15_4_8_0 | 1085986 | `91d5ea6e6352b7509083ab3d6a0a17d7e643cafd6b02523f581bc307eb2d5d11` |
| donor-P15_4_9_0 | 24941834 | `ed537eae813e9578e929cbdef45803e023276f6fb0aa3f71157ea32a69fe8819` |
| donor-P15_4_9_1 | 4322325 | `52692bf84a2dae677d84519aa98ff4b174ea0eeb1c46664247d4cc9edc20a791` |
| donor-P15_5_10_0 | 101430677 | `cbf86613a7110bdc4444064cb83e787fd5eebefdccb6b66fdd51db2a1663fb54` |
| donor-P15_5_11_1 | 279553916 | `4798bf3a4c4bc569496b0bba95d721a0e97ac69a500731e022aeccd7171c0761` |
| donor-P15_5_13_1 | 3710259 | `8047c43d782794a01b8325be0353ab1e68d638e2c04562094b6c72349f46b0b2` |
| donor-P15_5_9_0 | 4079773 | `a4ddec78605a5169b575041279f5a7a9d8eba55d1df76bedee246b396ef36362` |
| donor-P15_5_9_1 | 837670 | `062b7e22b089dca8c24388774796fc005febe32cea56e9d277330426616105f7` |
| donor-P15_6_10_1 | 1332148 | `0574df22c8d5ba6ade35699766f42156e2d8e66faa5cc45bf5217bc02b6388ce` |
| donor-P15_6_11_1 | 17213543 | `4f86766d3e7653f6adfd7837a940fd7a8b6adab6d7985786ff609d3db53b66d3` |
| donor-P15_6_12_1 | 44762152 | `32d6f25704e5b41108522dc853b58ea678ee5d228e974733c51fc063b02482cc` |
| donor-P15_6_9_0 | 613853 | `4caddc5f6366727afdf518938f752e5c766915f79abb6d14bfeff84d0efbe50f` |
| first-failure-lean-sources | 645331762 | `33dc3f1fb711b63b9e85fe7a67e7c541fdd85fd97db6cd4cc59ee304827f1c6d` |
| lower-workspace | 393023303 | `0e109edb8e09d36e5ce074a3013814083207d9f64debbe54ee237b36b98b9dc1` |

## Residual

Prior-art/priority audit for the 3N variant and Sven's explicit
go-ahead remain before any registry submission. The Actions copies
still expire (donors 2026-12-27, source archive 2027-03-20); the
preserved local copies above are the permanent record. The replay
workflow's 28 inputs and base-workspace now fetch preserved wrappers
(expires 2027-03-22; base inner pin
`0895d0a84a9ee252ffc437a4e70328be86fb885ced67756174fcb8311fba17d5`,
contents verified identical to the original base-workspace zip
2026-12-23). Residual expiry: first-failure-lean-sources is still
fetched from run 50672883891 (expires 2027-03-20, no preserved
wrapper yet); its tarball digest is pinned in the workflow.
