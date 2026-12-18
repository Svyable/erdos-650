# v3 Base.lean Memory Diagnosis & Baseline Benchmark

- **Base commit:** `7af2df71904c8e838bcf1cab0d4d6a927704bd63` (PR #117)
- **Toolchain:** Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
- **Host:** Linux x86_64, 8 cores, 15 GiB RAM (12 GiB available), 0 swap
- **Method:** `os.wait4` `ru_maxrss` (peak RSS) and monotonic wall-clock timer, separating tree generation (`gen.py`), splitting (`split.py`), and Lean kernel checking (`lean -DwarningAsError=true`).

## 1. Tree Generation (separate from proof checking)

| Profile | Vertices (`W`) | Tree nodes | Families (`nf`) | `gen.py` wall time | `gen.py` peak RSS |
|---|---:|---:|---:|---:|---:|
| `P13_3_10_1` | 383 | 32,119 | 2,373 | 50.89 s | 81.9 MiB |
| `P15_7_11_1` | 324 | 871 | 130 | 1.79 s | 78.8 MiB |

`split.py` (unmodified v3, `CH=1000 G=8`): `0.64 s` total for both profiles.
- `P13_3_10_1/Base.lean`: 447.5 KiB, 401 lines, `W = 383`, `nf = 2373`, `A` decimal length 44,143 digits.
- `P15_7_11_1/Base.lean`: 96.9 KiB, 342 lines, `W = 324`, `nf = 130`, `A` decimal length 31,595 digits.

## 2. Baseline Single-Module Lean Proof Check (`F3_JOBS=1`, unmodified v3)

| Module | Exit | Proof wall time | Peak RSS (KiB) | Peak RSS (GiB) |
|---|---:|---:|---:|---:|
| `P13_3_10_1/Base` | 0 | 106.57 s | 7,207,484 | 6.87 GiB |
| `P15_7_11_1/Base` | 0 | 47.02 s | 4,760,084 | 4.54 GiB |

### Single-module vs concurrency diagnosis
`P13_3_10_1/Base` **succeeds** on its own (`F3_JOBS=1`) at **6.87 GiB** peak RSS on a 15 GiB host, and `P15_7_11_1/Base` takes **4.54 GiB**. With `F3_JOBS=3`, three concurrent `Base` compilations of comparable size require ~18–21 GiB RAM, exceeding a 15–16 GiB host (or 7 GiB CI runner) and triggering the OOM killer. Thus the crash is a **combination** of very high single-module RSS (6.87 GiB) multiplied by `F3_JOBS=3` concurrency.

## 3. Component Breakdown of `P13_3_10_1/Base` (`F3_JOBS=1`)

| Variant | Exit | Wall time | Peak RSS (KiB) | Peak RSS (GiB) | Delta over `DataOnly` |
|---|---:|---:|---:|---:|---:|
| `DataOnly` (defs only, no theorems) | 0 | 36.29 s | 1,082,792 | 1.03 GiB | — |
| `OnlyAok` (defs + `adjsOK`) | 0 | 35.87 s | 1,093,220 | 1.04 GiB | +0.01 GiB (+10 MiB) |
| `OnlyFok` (defs + `famsOK`) | 0 | 37.34 s | 1,465,356 | 1.40 GiB | +0.37 GiB (+374 MiB) |
| `OnlyVok` (defs + `vtxsOK`) | 0 | 103.24 s | 7,040,888 | 6.71 GiB | +5.68 GiB (+5,818 MiB) |
| Full `Base` (all 3 theorems) | 0 | 106.57 s | 7,207,484 | 6.87 GiB | +5.84 GiB |

### Takeaway
- **`vtxsOK`** (specifically the quadratic `tableOK 0 vs` kernel reduction) accounts for **5.68 GiB** (+5,818 MiB) of the 6.87 GiB peak RSS and ~67 s of the 106.57 s wall time.
- **`adjsOK`** adds only +10 MiB on `W = 383`, though sharding it alongside `tableOK` via `adjsPrefixOK` + `adjsOK_of_prefix_drop` future-proofs larger `W` profiles at negligible cost.
- **`famsOK`** adds +374 MiB (and `F`/`fams` live only in `Base`, not needed in `TableData` or `TableRows` shards).
