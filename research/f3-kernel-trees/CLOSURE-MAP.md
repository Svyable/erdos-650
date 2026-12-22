# Open 3N: closure status (updated 2026-12-22)

**The Dec 18 checklist below is superseded.** The 16-label rung and the
first failure at 17 were assembled in one pinned CI workspace on
2026-12-20 and merged in #135/#148 (width extension #150, source
preservation #149):

- `KernelClosure.first_failure : IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17`
  compiled in run 50579422593 (final job 156070330029): all 26 donor
  imports present, deleting any one fails, `AXIOM_AUDIT_PASS 4 required,
  174 audited`, standard axioms only (`propext`, `Classical.choice`,
  `Quot.sound`). Lower ranks are inside the same workspace via
  `Closure` (through 13 marks) plus the ranked 14-mark rung; the
  15-mark rung is `RankedRank15` generated from the 26 donors, which
  include the Dec 18 outstanding targets `P15_3_9_0` and `P15_4_9_0`.
- This is the open-3N variant, not the original open-2N statement, and
  no external registration or priority claim is made.

**Residual, exact:** standalone archival replay. Some checked inputs
live in CI artifacts: donor artifacts from run 50579422593 expire
2026-12-27; the recovered source archive from #149 (run 50672883891,
22,757 Lean modules incl. all 26 donors, `FirstFailure.tar.zst`
SHA-256 `caf09f498aa64d0898024d64288ad08e7db34532cce5e9e9e36c4b1d5d21227f`)
expires 2027-03-20. Independent replay from that archive, without the
original run's artifacts, is the remaining certification step. A
shorter human-readable proof (mixed-label families with three or more
mixed labels) remains open as mathematics, separate from this
certificate; see draft #163/#164.

---

# Open 3N: exact first-failure checklist

Snapshot: 2026-12-18, from #116 at `712a079`, #117 at `7af2df7`, and #119 at `38a0d3e`. These receipts are across branches, **not** a final coverage build.

**Upper side complete:** merged [#45](https://github.com/Svyable/erdos-650/pull/45) proves `Erdos650Three.f3_seventeen_le_sixteen`. The missing result is the universal lower side at 16, not a new search for a 17-label witness. This is the open-3N variant, not the original open-2N statement.

**16-label rung (15 marks):** the required-profile predicate in `coverage.py` yields 48 nontrivial obligations. There are 19 named Lean replay receipts on #116 (13 in `retry-lean-dec18.jsonl`, five others in its README, plus the #115 sample) and nine named local receipts on #119 (including loose mirror conclusions). Five overlap, giving **23 distinct obligations with receipts**. This is not 23 imports verified on one head: reuse theorem endpoints after integrating or replay the corresponding tokens with a compatible checker. In particular `P15_3_13_1` already has a #116 receipt; a v3 replay of it is integration work, not fresh coverage.

### Outstanding: 25 obligations from 20 independent targets

Use the displayed destination as a mirror only for a loose case with the proved `refuteLooseMirror`. Strict cases and self-reflections have no second conclusion. Start with `P15_3_9_0` and `P15_4_9_0`: each new loose certificate could close two obligations. Then try the other three loose pairs while budgeting distinct runs for strict profiles.

| Independent profile | Also covers |
| --- | --- |
| `P15_3_9_0` | `P15_6_12_0` |
| `P15_3_10_0` | `P15_5_12_0` |
| `P15_3_10_1` | Strict; no mirror |
| `P15_3_11_0` | `P15_4_12_0` |
| `P15_3_11_1` | Strict; no mirror |
| `P15_3_12_0` | Loose; self-reflected |
| `P15_3_12_1` | Strict; no mirror |
| `P15_4_9_0` | `P15_6_11_0` |
| `P15_4_10_0` | `P15_5_11_0` |
| `P15_4_10_1` | Strict; no mirror |
| `P15_4_11_0` | Loose; self-reflected |
| `P15_4_11_1` | Strict; no mirror |
| `P15_4_12_1` | Strict; no mirror |
| `P15_5_10_0` | Loose; self-reflected |
| `P15_5_10_1` | Strict; no mirror |
| `P15_5_11_1` | Strict; no mirror |
| `P15_5_12_1` | Strict; no mirror |
| `P15_6_10_1` | Strict; no mirror |
| `P15_6_11_1` | Strict; no mirror |
| `P15_6_12_1` | Strict; no mirror |

### Deduplicated receipt list (23)

`P15_2_10_0`, `P15_2_11_0`, `P15_2_11_1`, `P15_2_12_0`, `P15_2_12_1`, `P15_2_13_0`, `P15_2_13_1`, `P15_3_13_0`, `P15_3_13_1`, `P15_3_9_1`, `P15_4_13_0`, `P15_4_13_1`, `P15_4_8_0`, `P15_4_9_1`, `P15_5_13_0`, `P15_5_13_1`, `P15_5_9_0`, `P15_5_9_1`, `P15_6_10_0`, `P15_6_9_0`, `P15_7_11_0`, `P15_7_11_1`, `P15_7_12_1`.

### Final Lean gate

1. Put the named profile proofs into one pinned build. Search output or green sample CI is not an import. For generated v3 files, run the table shards and the optional family adapter, then `Base → Subs → (Q* and Root in parallel) → All`; only `.closed` with the standard-axiom audit counts. #116 and v3 use different checker versions; do not assume the raw token format is interchangeable. Mirror coverage must still import its donor.
2. Account for lower ranks too: current `KernelBridge.Covers 15` requires **56** nontrivial profiles with at most 13 marks, **37** at exactly 14 marks, and **48** at exactly 15 marks (141 total before reflection). Main's [#37](https://github.com/Svyable/erdos-650/pull/37) already establishes the mathematical range through 13 labels by its own route; that is not automatically a v3 `Covers` module. The #117 exact-head workflow for 14 labels was queued at this snapshot. Either finish and import the lower-rank coverage or supply a checked bridge that explicitly removes those obligations.
3. Build `KernelCoverage.kernel_coverage`, then `KernelClosure.f3_exact` and `KernelClosure.first_failure : IsLeast {m : ℕ | f3 m < m} 17` on the same pinned head. Run a missing-donor control, warning-fatal Lean and a transitive axiom audit (only `propext`, `Classical.choice`, `Quot.sound`), then exact-head CI.
