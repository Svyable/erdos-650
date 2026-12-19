# Replay-time levers (benchmark only)

`bench3.sh` replays one fixed, already-closed 16-label tree (`P15_3_9_0` from
`f3-kernel-trees/replay/`) several times and reports wall time, summed CPU time
and peak memory of the piece replay for:

- shard size `CH` and pieces per file `G` (production: `CH=350 G=4`, 2 jobs),
- 4 parallel jobs instead of 2,
- a timing-only checker variant (`TreeDefsFast.lean`) in which a branch reads
  the vertex's own mask from the Braun tree and a family cover reads small masks
  from a Braun tree, instead of shifting the packed `A` and `F` numbers.

`TreeDefsFast` is not linked to `TreeSound` and proves nothing about a profile.
It only says how much a sound version could save; any lever kept for production
needs its own soundness proof first.

`piece_costs.py` fits per-piece times from the `G=1` run against the leaf kinds
each piece holds, to show where replay time goes.
