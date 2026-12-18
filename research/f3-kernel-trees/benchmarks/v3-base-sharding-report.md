# v3 Base.lean Sharding: Diagnosis, Cross-Shard Mutation Tests, and Benchmarks

- **Base commit:** `7af2df71904c8e838bcf1cab0d4d6a927704bd63` (PR #117, untouched)
- **Toolchain:** Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
- **Host:** Linux x86_64, 8 cores, 15 GiB RAM (12 GiB available), 0 swap
- **Method:** `os.wait4` `ru_maxrss` (peak RSS per process) and monotonic wall-clock timer, separating tree generation (`gen.py`), splitting (`split.py`), and Lean kernel checking (`lean -DwarningAsError=true`).
- **Semantic checker:** `TreeSound.lean` and `KernelBridge.lean` are **unchanged**; existing `tableOK`, `adjsOK`, `famsOK`, and `vtxsOK` definitions in `TreeDefs.lean` are **unchanged**.

## 1. Tree Generation (separate from Lean proof checking)

| Profile | Vertices (`W`) | Tree nodes | Families (`nf`) | `gen.py` wall | `gen.py` peak RSS | `split.py` wall |
|---|---:|---:|---:|---:|---:|---:|
| `P13_3_10_1` | 383 | 32,119 | 2,373 | 50.89 s | 81.9 MiB | 0.48 s |
| `P15_7_11_1` | 324 | 871 | 130 | 1.79 s | 78.8 MiB | 0.16 s |
| `P13_3_10_0` | 392 | 17,325 | — | 26.45 s | 80.5 MiB | 0.50 s |

## 2. Single-Module vs Concurrency Diagnosis (Unmodified v3, `TABLE_ROWS=0`, `F3_JOBS=1`)

| Module | Exit | Proof wall | Peak RSS (KiB) | Peak RSS (GiB) |
|---|---:|---:|---:|---:|
| `P13_3_10_1/Base` | 0 | 106.57 s | 7,207,484 | 6.87 GiB |
| `P15_7_11_1/Base` | 0 | 47.02 s | 4,760,084 | 4.54 GiB |

`P13_3_10_1/Base` succeeds solo (`F3_JOBS=1`) at **6.87 GiB** on a 15 GiB host. Under `F3_JOBS=3`, three concurrent `Base` builds require ~18–21 GiB RAM, exceeding a 15–16 GiB host (or 7 GiB CI runner) and triggering the OOM killer.

### Component Breakdown of `P13_3_10_1/Base` (`F3_JOBS=1`, unsharded)

| Variant | Wall | Peak RSS (KiB) | Peak RSS (GiB) | Delta over `DataOnly` |
|---|---:|---:|---:|---:|
| `DataOnly` (defs only) | 36.29 s | 1,082,792 | 1.03 GiB | — |
| `OnlyAok` (defs + `adjsOK`) | 35.87 s | 1,093,220 | 1.04 GiB | +0.01 GiB (+10 MiB) |
| `OnlyFok` (defs + `famsOK`) | 37.34 s | 1,465,356 | 1.40 GiB | +0.37 GiB (+374 MiB) |
| `OnlyVok` (defs + `vtxsOK`) | 103.24 s | 7,040,888 | 6.71 GiB | +5.68 GiB (+5,818 MiB) |
| Full `Base` (all 3 theorems) | 106.57 s | 7,207,484 | 6.87 GiB | +5.84 GiB |

## 3. Sharded Design (`TABLE_ROWS=24` default, `0` disables)

Ported the suffix-reassembly pattern from PR #116 to v3:
- `TreeDefs.lean`: added `tablePrefixOK`, `tableOK_of_prefix_drop`, `adjsPrefixOK`, `adjsOK_of_prefix_drop`, and `vtxsOK_of_parts`. All three theorems depend only on `[propext]`.
- `TableData.lean`: defines `p`, `keys`, `v0..v{W-1}`, `vs`, `vt`, `W`, `A` (omitting `F`, `nf`, `fams` so shards never pay their elaboration/import cost).
- `TableRows{r}.lean`: proves `tablePrefixOK st ln (vs.drop st) = true` (checking each row `st..st+ln-1` against its **entire later suffix**, preserving every cross-shard comparison) and `adjsPrefixOK A W st ln (vs.drop st) = true`.
- `Base.lean`: defines `F`, `nf`, `fams`, proves `fok`, and reassembles the exact same `aok : adjsOK A W 0 vs = true` and `vok : vtxsOK p keys vs vt = true`.

## 4. Before vs After Base-Stage Comparison (`F3_JOBS=1`, `TABLE_ROWS=24`)

| Profile | Unsharded Base wall | Unsharded Base peak RSS | Sharded Base-stage wall | Sharded Base-stage peak RSS | Heaviest `TableRows` shard | RSS reduction |
|---|---:|---:|---:|---:|---:|---:|
| `P13_3_10_1` | 106.57 s | 6.87 GiB (7,207,484 KiB) | 82.61 s | 1.80 GiB (1,887,376 KiB, `Base`) | 1.11 GiB (`TableRows0`, 5.40 s) | **3.8×** |
| `P15_7_11_1` | 47.02 s | 4.54 GiB (4,760,084 KiB) | 37.01 s | 1.05 GiB (1,102,700 KiB, `Base`) | 0.99 GiB (`TableRows1`, 5.16 s) | **4.3×** |

## 5. Full Per-Stage Breakdown (`TABLE_ROWS=24`, `CH=1000`, `G=8`, `F3_JOBS=1`)

### `P13_3_10_1` (`W=383`, 16 `TableRows` shards, 4 `Q` modules)
| Stage | Modules | Total wall | Peak RSS (KiB) | Peak RSS (GiB) | Peak module |
|---|---:|---:|---:|---:|---|
| `TableData` | 1 | 1.76 s | 569,488 | 0.54 GiB | `TableData` |
| `TableRows*` | 16 | 39.77 s | 1,165,044 | 1.11 GiB | `TableRows0` (5.40 s) |
| `Base` | 1 | 41.08 s | 1,887,376 | 1.80 GiB | `Base` |
| `Subs` | 1 | 0.31 s | 514,376 | 0.49 GiB | `Subs` |
| `Q*` | 4 | 70.14 s | 2,206,380 | 2.10 GiB | `Q0` (19.80 s) |
| `Root` | 1 | 1.80 s | 810,248 | 0.77 GiB | `Root` |
| `All` | 1 | 1.36 s | 1,781,508 | 1.70 GiB | `All` |
| **Total** | **25** | **156.22 s** | **2,206,380** | **2.10 GiB** | **`Q0`** |

### `P15_7_11_1` (`W=324`, 14 `TableRows` shards, 0 `Q` modules)
| Stage | Modules | Total wall | Peak RSS (KiB) | Peak RSS (GiB) | Peak module |
|---|---:|---:|---:|---:|---|
| `TableData` | 1 | 1.20 s | 563,636 | 0.54 GiB | `TableData` |
| `TableRows*` | 14 | 31.56 s | 1,041,368 | 0.99 GiB | `TableRows1` (5.16 s) |
| `Base` | 1 | 4.25 s | 1,102,700 | 1.05 GiB | `Base` |
| `Subs` | 1 | 0.25 s | 503,552 | 0.48 GiB | `Subs` |
| `Root` | 1 | 3.04 s | 889,132 | 0.85 GiB | `Root` |
| `All` | 1 | 1.44 s | 1,761,268 | 1.68 GiB | `All` |
| **Total** | **19** | **41.74 s** | **1,761,268** | **1.68 GiB** | **`All`** |

### `P13_3_10_0` (`W=392`, 17 `TableRows` shards, 2 `Q` modules)
| Stage | Modules | Total wall | Peak RSS (KiB) | Peak RSS (GiB) | Peak module |
|---|---:|---:|---:|---:|---|
| `TableData` | 1 | 1.84 s | 580,824 | 0.55 GiB | `TableData` |
| `TableRows*` | 17 | 44.26 s | 1,195,996 | 1.14 GiB | `TableRows0` (6.39 s) |
| `Base` | 1 | 55.03 s | 2,023,220 | 1.93 GiB | `Base` |
| `Subs` | 1 | 0.34 s | 511,172 | 0.49 GiB | `Subs` |
| `Q*` | 2 | 43.42 s | 2,548,436 | 2.43 GiB | `Q0` (24.79 s) |
| `Root` | 1 | 2.68 s | 948,304 | 0.90 GiB | `Root` |
| `All` | 1 | 1.47 s | 1,771,936 | 1.69 GiB | `All` |
| **Total** | **24** | **149.04 s** | **2,548,436** | **2.43 GiB** | **`Q0`** |

Note: With `Base` sharded down to 1.05–1.93 GiB, `Q0` (2.10–2.43 GiB at `G=8`) is now the highest-RSS stage on multi-piece profiles.

## 6. Cross-Shard Mutation Rejection Tests (`P13_3_10_1`, `TABLE_ROWS=24`)

Shard 0 (`TableRows0`) checks rows `0..23`; shard 1 (`TableRows1`) checks rows `24..47`. The smallest cross-shard neighbor of `v0` with `w >= 24` is `w = 26`.

1. **Mutation A (forward cross-shard edge `v0 -> v26` in `tableOK`):**
   Cleared bit `26` in `v0.adj` and updated packed `A` at bit `0*383 + 26` consistently (so `adjsOK` remained valid).
   - `TableRows0` **REJECTED** (`exit=1`, `0.29 s`):
     ```
     P13_3_10_1/TableRows0.lean:5:65: error: Tactic `decide` proved that the proposition
       tablePrefixOK 0 24 (List.drop 0 vs) = true
     is false
     ```
2. **Mutation B (reverse cross-shard edge `v26 -> v0` in `tableOK`):**
   Cleared bit `0` in `v26.adj` (shard 1 vertex pointing to shard 0 vertex) and updated packed `A` at bit `26*383 + 0` consistently.
   - `TableRows0` **REJECTED** (`exit=1`, `0.28 s`):
     ```
     P13_3_10_1/TableRows0.lean:5:65: error: Tactic `decide` proved that the proposition
       tablePrefixOK 0 24 (List.drop 0 vs) = true
     is false
     ```
3. **Mutation C (packed adjacency mismatch in `adjsOK` on shard 1):**
   Flipped bit `26*383 + 0` in packed `A` only, leaving `v26.adj` untouched.
   - `TableRows1` **REJECTED** (`exit=1`, `6.31 s`):
     ```
     P13_3_10_1/TableRows1.lean:6:69: error: Tactic `decide` proved that the proposition
       adjsPrefixOK A W 24 24 (List.drop 24 vs) = true
     is false
     ```

## 7. End-to-End `check.sh` & Axiom Audit

- `F3_JOBS=3 TABLE_ROWS=24 check.sh p_13_3_10_1.json p_15_7_11_1.json`: **PASS** in **104 s** wall time, `AXIOM_AUDIT_PASS 6 required, 29 audited, standard axioms only`.
- `F3_COVERAGE=1 F3_CLOSE=1 F3_NMAX=10 F3_JOBS=4 check.sh` (default samples + `Coverage` + `KernelBridge` + `Closure`): **PASS** in **51 s** wall time, `AXIOM_AUDIT_PASS 12 required, 57 audited, standard axioms only`.
- Checked declarations and `#print axioms`:
  - `KernelTree.tableOK_of_prefix_drop`: `[propext]`
  - `KernelTree.adjsOK_of_prefix_drop`: `[propext]`
  - `KernelTree.vtxsOK_of_parts`: `[propext]`
  - `P13_3_10_1.closed`: `[propext, Classical.choice, Quot.sound]`
  - `P15_7_11_1.closed`: `[propext, Classical.choice, Quot.sound]`
  - `P13_3_10_0.closed`: `[propext, Classical.choice, Quot.sound]`

*Note: Individual profile passes (`P13_3_10_1.closed`, `P15_7_11_1.closed`, `P13_3_10_0.closed`) and `NMAX=10` sample closure are NOT global 16-label coverage and do not claim `f₃(16) = 16`.*
