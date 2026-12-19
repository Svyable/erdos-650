# Rank-15 replay checkpoint

These 16-label inputs are not universal coverage. Do not add a profile to
the dispatcher list on the strength of a generated JSON alone.

| File | Nodes | Replay at this checkpoint | SHA-256 (raw JSON) |
| --- | ---: | --- | --- |
| `p_15_5_9_1.json.gz` | 375 | Lean passed through `All`, 8 required and 32 audited, standard axioms only | `31685a013c9b2a14c82369a4cb27c542e0ff80370cac64fecf570c29473e59e2` |
| `pending/p_15_6_11_1.json.gz` | 165001 | Lean All and standard-axiom audit passed; ranked mirror `P15_5_10_1.closed_ranked` passed | `acb72042acfd7a08a37fd8317a372d0551246a4d01c2cfa8eb68b6ff592bfb2e` |
| `p_15_3_13_1.json.gz` | 29117 | Lean All with family reuse; 12 required and 36 audited, standard axioms only | `b1b44cc811590f3c01d1aa667ca97d802bc7e55bc5c3f658da537adac4c54602` |
| `pending/p_15_4_9_0.json.gz` | 220387 | generated only; loose mirror donor for `P15_6_11_0` | `5c7d4da0a98e733e02b2c4da958ee1ce354b279e65997767f1e490c240f51621` |

Decompress with `gzip -dc`, verify the raw hash, and pass the uncompressed
JSON to `check.sh` on Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Use `TABLE_ROWS=24 F3_FAMILY_ROWS=128 CH=350 G=4` and constrain
`F3_JOBS` on small runners. Count a donor only after `.closed` compiles
and the required axiom audit passes. Exact first failure still needs the
full ranked dispatcher and final closure build.
