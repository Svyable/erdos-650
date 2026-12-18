# Grok divide-and-conquer slice: full 14-mark layer (`n = 14`, 37 profiles)

**Status:** IN PROGRESS (claimed 2026-12-18)  
**Branch:** `research/f3-n14-closure-grok` (built on `#119` `4fd64ec` + `#118` `543db45` Base sharding)  
**Toolchain:** Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `-DwarningAsError=true`, unchanged `TreeSound.lean` / `KernelBridge.lean`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Coordination

- **Owned by this branch:** All **37 required 14-mark (`n = 14`) profiles** from `F3_NMAX=14 python3 research/f3-kernel-trees/coverage.py --required`.
- **Untouched / left to Sven & ChatGPT (`#119`):** `P15_3_9_0`, `P15_4_9_0`, their mirrors (`P15_6_12_0`, `P15_6_11_0`), and all `#117` / `#119` branches.
- **Honest scope:** Closing all 37 `n = 14` profiles provides the complete 14-mark rung receipt for the two-rung assembly; it does **not** by itself establish global 16-label coverage (`f₃(16) = 16`).

## Claimed `n = 14` Ledger (37 profiles)

| Module | Profile | Status | Nodes | Gen wall (s) | Lean wall (s) | Peak RSS | JSON SHA-256 |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| `P14_3_8_0` | `14 3 8 0` | claimed | — | — | — | — | — |
| `P14_4_8_0` | `14 4 8 0` | claimed | — | — | — | — | — |
| `P14_5_8_0` | `14 5 8 0` | claimed | — | — | — | — | — |
| `P14_3_9_0` | `14 3 9 0` | claimed | — | — | — | — | — |
| `P14_3_9_1` | `14 3 9 1` | claimed | — | — | — | — | — |
| `P14_4_9_0` | `14 4 9 0` | claimed | — | — | — | — | — |
| `P14_4_9_1` | `14 4 9 1` | claimed | — | — | — | — | — |
| `P14_5_9_0` | `14 5 9 0` | claimed | — | — | — | — | — |
| `P14_5_9_1` | `14 5 9 1` | claimed | — | — | — | — | — |
| `P14_6_9_0` | `14 6 9 0` | claimed | — | — | — | — | — |
| `P14_2_10_0` | `14 2 10 0` | claimed | — | — | — | — | — |
| `P14_2_10_1` | `14 2 10 1` | claimed | — | — | — | — | — |
| `P14_3_10_0` | `14 3 10 0` | claimed | — | — | — | — | — |
| `P14_3_10_1` | `14 3 10 1` | claimed | — | — | — | — | — |
| `P14_4_10_0` | `14 4 10 0` | claimed | — | — | — | — | — |
| `P14_4_10_1` | `14 4 10 1` | claimed | — | — | — | — | — |
| `P14_5_10_0` | `14 5 10 0` | claimed | — | — | — | — | — |
| `P14_5_10_1` | `14 5 10 1` | claimed | — | — | — | — | — |
| `P14_6_10_0` | `14 6 10 0` | claimed | — | — | — | — | — |
| `P14_6_10_1` | `14 6 10 1` | claimed | — | — | — | — | — |
| `P14_2_11_0` | `14 2 11 0` | claimed | — | — | — | — | — |
| `P14_2_11_1` | `14 2 11 1` | claimed | — | — | — | — | — |
| `P14_3_11_0` | `14 3 11 0` | claimed | — | — | — | — | — |
| `P14_3_11_1` | `14 3 11 1` | claimed | — | — | — | — | — |
| `P14_4_11_0` | `14 4 11 0` | claimed | — | — | — | — | — |
| `P14_4_11_1` | `14 4 11 1` | claimed | — | — | — | — | — |
| `P14_5_11_0` | `14 5 11 0` | claimed | — | — | — | — | — |
| `P14_5_11_1` | `14 5 11 1` | claimed | — | — | — | — | — |
| `P14_6_11_0` | `14 6 11 0` | claimed | — | — | — | — | — |
| `P14_6_11_1` | `14 6 11 1` | claimed | — | — | — | — | — |
| `P14_2_12_0` | `14 2 12 0` | claimed | — | — | — | — | — |
| `P14_2_12_1` | `14 2 12 1` | claimed | — | — | — | — | — |
| `P14_3_12_0` | `14 3 12 0` | claimed | — | — | — | — | — |
| `P14_3_12_1` | `14 3 12 1` | claimed | — | — | — | — | — |
| `P14_4_12_0` | `14 4 12 0` | claimed | — | — | — | — | — |
| `P14_4_12_1` | `14 4 12 1` | claimed | — | — | — | — | — |
| `P14_5_12_1` | `14 5 12 1` | claimed | — | — | — | — | — |
