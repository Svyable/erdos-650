# Grok divide-and-conquer slice: full 14-mark layer (`n = 14`, 37 profiles)

**Status:** IN PROGRESS — **34 / 37 Lean-closed**, **37 / 37 generated (0 survivors)**; replaying final 3 at `jobs=3` (`P14_4_10_0` → `P14_4_11_1` → `P14_4_10_1`), then sealing `Rank14.lean` (`KernelBridge.ClosesRank 14`).  
**Branch:** `research/f3-n14-closure-grok` (built on `#119` `4fd64ec` + `#118` `543db45` Base sharding + `#121` exact-gap `c47a50c`, hex-chunk `4df2616`, mixed-key cover `1a4d036`)  
**Toolchain:** Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `-DwarningAsError=true`, unchanged `TreeSound.lean` / `KernelBridge.lean`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Verified Batches
- **Batch 1 (20 fast profiles, `< 15k` nodes):** `TABLE_ROWS=24 CH=500 G=4 F3_JOBS=4` (+ `family-split.py --rows 128` on `P14_3_12_1`), Lean wall `393.8s`, peak RSS `2.61 GiB`, `AXIOM_AUDIT_PASS`.
- **Batch 2 (5 larger profiles + `P14_5_11_0` mirror = 26/37):** `TABLE_ROWS=24 CH=350 G=4 F3_JOBS=4` + `family-split.py --rows 128`, Lean wall `436.3s`, `AXIOM_AUDIT_PASS`.
- **Batch 3 (`P14_4_9_0` + `P14_5_10_0` mirror + `P14_3_11_0` = 29/37):** `TABLE_ROWS=24 CH=350 G=4 F3_JOBS=4` + `family-split.py --rows 128`, peak RSS `3.48 GiB`, `AXIOM_AUDIT_PASS`.
- **Batch 4 (`P14_3_11_1` + `P14_5_11_1` = 31/37):** `TABLE_ROWS=24 CH=350 G=4 F3_JOBS=4` + `family-split.py --rows 128`, Lean wall `591.8s`, peak RSS `3.26 GiB`, `AXIOM_AUDIT_PASS`.
- **Batch 5 (`P14_3_10_0` + `P14_4_11_0` mirror + `P14_3_10_1` = 34/37):** `TABLE_ROWS=24 CH=350 G=4 F3_JOBS=3` + `family-split.py --rows 128`, `AXIOM_AUDIT_PASS 39 required, 71 audited, standard axioms only`.

## `n = 14` Ledger (37 profiles)

| Module | Profile | Status | Nodes | Gen wall (s) | Lean wall (s) | Peak RSS | JSON SHA-256 |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| `P14_3_8_0` | `14 3 8 0` | **LEAN_PASS** | 1521 | 2.41 | batch-1 (20) | ≤3.48 GiB | `67eba90b80c7ac07…` |
| `P14_4_8_0` | `14 4 8 0` | **LEAN_PASS** | 1407 | 2.40 | batch-1 (20) | ≤3.48 GiB | `ea4bf016eaf2a853…` |
| `P14_5_8_0` | `14 5 8 0` | **LEAN_PASS** | 13 | 0.58 | batch-1 (20) | ≤3.48 GiB | `c594403280b1f588…` |
| `P14_3_9_0` | `14 3 9 0` | **LEAN_PASS** | 68005 | 93.07 | batch-2 (5) | ≤3.48 GiB | `7ff8747248af9062…` |
| `P14_3_9_1` | `14 3 9 1` | **LEAN_PASS** | 25407 | 36.01 | batch-2 (5) | ≤3.48 GiB | `b63fa4bea5e297cc…` |
| `P14_4_9_0` | `14 4 9 0` | **LEAN_PASS** | 85253 | 127.41 | batch-3 (3) | ≤3.48 GiB | `4ff92a58cfc7a005…` |
| `P14_4_9_1` | `14 4 9 1` | **LEAN_PASS** | 17081 | 26.94 | batch-2 (5) | ≤3.48 GiB | `9a650d5edcc67574…` |
| `P14_5_9_0` | `14 5 9 0` | **LEAN_PASS** | 9531 | 14.02 | batch-1 (20) | ≤3.48 GiB | `4480a5cd42ceba72…` |
| `P14_5_9_1` | `14 5 9 1` | **LEAN_PASS** | 597 | 1.26 | batch-1 (20) | ≤3.48 GiB | `cdcd249e14781f96…` |
| `P14_6_9_0` | `14 6 9 0` | **LEAN_PASS** | 31 | 0.52 | batch-1 (20) | ≤3.48 GiB | `0776660505247051…` |
| `P14_2_10_0` | `14 2 10 0` | **LEAN_PASS** | 617 | 1.40 | batch-1 (20) | ≤3.48 GiB | `edf1a4448baab8b1…` |
| `P14_2_10_1` | `14 2 10 1` | **LEAN_PASS** | 665 | 1.52 | batch-1 (20) | ≤3.48 GiB | `e928151c7de3d4c3…` |
| `P14_3_10_0` | `14 3 10 0` | **LEAN_PASS** | 199101 | 269.05 | batch-5 (3) | ≤3.48 GiB | `35d6cb939760898a…` |
| `P14_3_10_1` | `14 3 10 1` | **LEAN_PASS** | 196127 | 274.24 | batch-5 (3) | ≤3.48 GiB | `9beda49140277cbb…` |
| `P14_4_10_0` | `14 4 10 0` | generated (replaying @ jobs=3) | 502687 | 938.24 | — | — | `49d2e925bf6a4ad4…` |
| `P14_4_10_1` | `14 4 10 1` | generated (queued @ jobs=3) | 335927 | 514.64 | — | — | `7938323f3b57ad5c…` |
| `P14_5_10_0` | `14 5 10 0` | **LEAN_PASS (mirror of `P14_4_9_0`)** | — | — | <2s | ≤3.48 GiB | mirror via `refuteLooseMirror` |
| `P14_5_10_1` | `14 5 10 1` | **LEAN_PASS** | 49285 | 72.51 | batch-2 (5) | ≤3.48 GiB | `a5806ba0793cb319…` |
| `P14_6_10_0` | `14 6 10 0` | **LEAN_PASS** | 1991 | 3.02 | batch-1 (20) | ≤3.48 GiB | `3ce1bfc31f0f51ba…` |
| `P14_6_10_1` | `14 6 10 1` | **LEAN_PASS** | 603 | 1.22 | batch-1 (20) | ≤3.48 GiB | `6df1f07ebf72106b…` |
| `P14_2_11_0` | `14 2 11 0` | **LEAN_PASS** | 631 | 1.34 | batch-1 (20) | ≤3.48 GiB | `67a82202e65f32f9…` |
| `P14_2_11_1` | `14 2 11 1` | **LEAN_PASS** | 1079 | 2.02 | batch-1 (20) | ≤3.48 GiB | `a82ef20647d0b74a…` |
| `P14_3_11_0` | `14 3 11 0` | **LEAN_PASS** | 114821 | 158.32 | batch-3 (3) | ≤3.48 GiB | `f11150961e456984…` |
| `P14_3_11_1` | `14 3 11 1` | **LEAN_PASS** | 162055 | 230.70 | batch-4 (2) | ≤3.48 GiB | `426ee55103cfd525…` |
| `P14_4_11_0` | `14 4 11 0` | **LEAN_PASS (mirror of `P14_3_10_0`)** | — | — | <2s | ≤3.48 GiB | mirror via `refuteLooseMirror` |
| `P14_4_11_1` | `14 4 11 1` | generated (queued @ jobs=3) | 443017 | 846.97 | — | — | `412ebb468256db0b…` |
| `P14_5_11_0` | `14 5 11 0` | **LEAN_PASS (mirror of `P14_3_9_0`)** | — | — | <2s | ≤3.48 GiB | mirror via `refuteLooseMirror` |
| `P14_5_11_1` | `14 5 11 1` | **LEAN_PASS** | 168785 | 251.90 | batch-4 (2) | ≤3.48 GiB | `90658ae06ddccb9c…` |
| `P14_6_11_0` | `14 6 11 0` | **LEAN_PASS** | 3309 | 4.99 | batch-1 (20) | ≤3.48 GiB | `59431d7f73f06670…` |
| `P14_6_11_1` | `14 6 11 1` | **LEAN_PASS** | 7845 | 11.78 | batch-1 (20) | ≤3.48 GiB | `139e06db35f492f2…` |
| `P14_2_12_0` | `14 2 12 0` | **LEAN_PASS** | 71 | 0.51 | batch-1 (20) | ≤3.48 GiB | `6a150219dd0abe96…` |
| `P14_2_12_1` | `14 2 12 1` | **LEAN_PASS** | 89 | 0.54 | batch-1 (20) | ≤3.48 GiB | `89abcaa1f9542704…` |
| `P14_3_12_0` | `14 3 12 0` | **LEAN_PASS** | 5011 | 7.43 | batch-1 (20) | ≤3.48 GiB | `f84338bba663fd03…` |
| `P14_3_12_1` | `14 3 12 1` | **LEAN_PASS** | 10673 | 15.75 | batch-1 (20) | ≤3.48 GiB | `b7cb4b216f3b9269…` |
| `P14_4_12_0` | `14 4 12 0` | **LEAN_PASS** | 9661 | 14.30 | batch-1 (20) | ≤3.48 GiB | `1e603e364a09a95c…` |
| `P14_4_12_1` | `14 4 12 1` | **LEAN_PASS** | 28831 | 43.74 | batch-2 (5) | ≤3.48 GiB | `9395d7269d849f85…` |
| `P14_5_12_1` | `14 5 12 1` | **LEAN_PASS** | 13933 | 19.63 | batch-1 (20) | ≤3.48 GiB | `99488bcad3f3468c…` |
