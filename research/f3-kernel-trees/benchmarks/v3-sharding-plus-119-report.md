# v3 Base Sharding (#118) + Mirror Replay & Frozen-Colour Generator (#119) Integration Report

**Scope.** This report verifies the combined `#118` (`TABLE_ROWS=24` `vtxsOK`/`adjsOK` sharding) and `#119` (`F3_FREEZE_COLOUR=1` generator + `PacketMirror.lean` loose-profile mirror transport) pipeline on three 16-label profiles (`P15_5_9_0`, its loose mirror `P15_6_10_0`, and strict `P15_5_9_1`). Per-profile passes are **not** global 16-label coverage and do **not** establish `f₃(16) = 16`.

- **Base:** `#119` head `feae71ebd476966ab370b95c99e21a1526a61478` merged cleanly with `#118` head `543db45ec41af2e12c72ba97589bc0e6a0fffec5` (zero merge conflicts; disjoint file sets).
- **Toolchain:** pinned Lean `v4.33.1` (`-DwarningAsError=true`), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Glue change:** `check.sh` now copies and compiles `PacketMirror.lean` when `F3_MIRROR=1` is set with `F3_COVERAGE=1`.
- **Semantic checker:** `TreeSound.lean`, `KernelBridge.lean`, and all semantic predicates (`tableOK`, `adjsOK`, `famsOK`, `vtxsOK`) are unchanged.

## Certificate Reproducibility (`F3_FREEZE_COLOUR=1`)

Both generated JSON certificates matched `MIRROR-REPLAY.md` byte-for-byte:
- `p_15_5_9_0.json` (27,637 nodes, `W=380`): SHA-256 `da66b734dd7e65f2e22101c119e152faa7c5449e5c3b3c903fe73872f17dec38`
- `p_15_5_9_1.json` (375 nodes, `W=350`): SHA-256 `0ad02de5d90e08b7dadca6a0571cd0fb0088f34886ae545419b2dd03d0886b1b`

## Per-Stage Lean Replay Benchmarks (`TABLE_ROWS=24`, `CH=350`, `G=4`, `F3_JOBS=1`)

Split time for both profiles together: `0.60s`. `PacketMirror.lean`: `6.36s`, peak RSS `1.66 GiB`.

### `P15_5_9_0` (total proof wall `163.45s`, overall peak RSS `1.69 GiB`)
| Stage | Modules | Sequential Wall | Peak RSS | Peak Module |
|---|---:|---:|---:|---|
| `TableData` | 1 | 1.60s | 0.54 GiB | `P15_5_9_0/TableData` |
| `TableRows` | 16 | 47.06s | 1.14 GiB | `P15_5_9_0/TableRows0` |
| `Base` | 1 | 30.75s | 1.68 GiB | `P15_5_9_0/Base` |
| `Subs` | 1 | 0.41s | 0.49 GiB | `P15_5_9_0/Subs` |
| `Q` | 16 | 80.06s | 1.26 GiB | `P15_5_9_0/Q6` |
| `Root` | 1 | 1.78s | 0.79 GiB | `P15_5_9_0/Root` |
| `All` | 1 | 1.79s | 1.69 GiB | `P15_5_9_0/All` |

### Mirror `P15_6_10_0` (via `PacketMirror.mirrorControl15`)
- `P15_6_10_0_Mirror`: `1.01s`, peak RSS `1.67 GiB` (no separate tree required).

### `P15_5_9_1` (strict, independent proof; total proof wall `45.94s`, overall peak RSS `1.67 GiB`)
| Stage | Modules | Sequential Wall | Peak RSS | Peak Module |
|---|---:|---:|---:|---|
| `TableData` | 1 | 1.35s | 0.54 GiB | `P15_5_9_1/TableData` |
| `TableRows` | 15 | 35.99s | 1.04 GiB | `P15_5_9_1/TableRows1` |
| `Base` | 1 | 4.56s | 1.13 GiB | `P15_5_9_1/Base` |
| `Subs` | 1 | 0.25s | 0.48 GiB | `P15_5_9_1/Subs` |
| `Root` | 1 | 2.64s | 0.81 GiB | `P15_5_9_1/Root` |
| `All` | 1 | 1.16s | 1.67 GiB | `P15_5_9_1/All` |

## Axiom Audit (`AXIOM_AUDIT_PASS`, standard axioms only)
- `KernelTree.tableOK_of_prefix_drop`: `[propext]`
- `KernelTree.adjsOK_of_prefix_drop`: `[propext]`
- `KernelTree.vtxsOK_of_parts`: `[propext]`
- `PacketSixteen.mirrorControl15`: `[propext, Classical.choice, Quot.sound]`
- `P15_5_9_0.closed`: `[propext, Classical.choice, Quot.sound]`
- `P15_6_10_0.closed`: `[propext, Classical.choice, Quot.sound]`
- `P15_5_9_1.closed`: `[propext, Classical.choice, Quot.sound]`
