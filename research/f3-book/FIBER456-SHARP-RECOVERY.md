# Exact failed-root recovery

Initial exact source: 0920186f51aa94b826d3443315fbab7114d8e5f2; Actions run 52009297156, base artifact 17935587434. Successful root shards 0,1,2,5 (66 roots) are immutable and independently replayed. Shard 3 retry continues on the same run; shard 4 had two external runner shutdowns without Lean diagnostics. The recovery workflow checks every retained source Git blob and every imported artifact SHA256 manifest at the old exact head. Only shard4's roots are recovered here, split into five jobs with transition costs 658,658,659,659,687, including second-root coverage for root15. The manual full workflow regenerates the entire proof from current source, without old artifacts.

Scope: abstract separated sum/difference pools 4/5/6, not a common-origin CRT attainment and not the complete #650 first-failure theorem.
