# Three more 16-label profile closures

Pinned Lean 4.33.1 / Mathlib 0df444a. The unchanged checker accepted both complete direct trees, including all table/family shards, Root, Q modules and All. `AXIOM_AUDIT_PASS 9 required, 39 audited, standard axioms only`. The separate mirror declaration also compiled with only `propext`, `Classical.choice` and `Quot.sound`.

| Profile | Evidence | JSON SHA-256 |
|---|---|---|
| P15_4_9_1 | direct; 18,985 nodes, 486 vertices | `d5ffec8838742a9bbd96646da109bf18ae857299e0583e771fc03877f1327ed0` |
| P15_5_9_0 | direct; 27,153 nodes, 380 vertices | `946d6ffe4a44aa4f826d668662fc878a72d82a0216d3bf93a00fe82bce270533` |
| P15_6_10_0 | mirror of P15_5_9_0 via `refuteLooseMirror` | same donor |

```sh
mkdir -p work
for p in 15_4_9_1 15_5_9_0; do
  gzip -dc "research/f3-kernel-trees/samples/n15-mixed-key/p_${p}.json.gz" > "work/p_${p}.json"
done
F3_WORK="$PWD/work/replay" TABLE_ROWS=24 F3_JOBS=2 CH=900 G=2 \
  bash research/f3-kernel-trees/check.sh work/p_15_4_9_1.json work/p_15_5_9_0.json
```

For the mirror, in the replay directory and with the same Lean search path, compile `PacketMirror.lean` from `research/f3-sixteen-coverage` and then `samples/n15-mixed-key/MirrorP15_6_10_0.lean` with warnings fatal. Audit the resulting `P15_6_10_0.closed`. The strict profile cannot be obtained from the loose reflection; its own direct tree was checked. This closes these profiles, not the full 16-label rung.
