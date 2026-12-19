# 16-label replay input: P15_3_9_0

Deterministically rebuilt with frozen colouring: 125,649 nodes, 578 vertices,
no reported survivor. It is generated input, not a theorem, until the current
replay passes. The earlier standard-axiom local proof of this profile and
its loose mirror P15_6_12_0 was reported separately.

```sh
# Run in research/f3-kernel-trees with F3_MATHLIB set.
work=$(mktemp -d)
gzip -dc replay/p_15_3_9_0.json.gz > "$work/p_15_3_9_0.json"
printf '%s  %s\n' e705cc5f2235252f08b811e873ae33c7e59a15ee58b6da003442bc1599b4f9fc \
  "$work/p_15_3_9_0.json" | sha256sum -c -
F3_WORK="$work/build" F3_JOBS=2 TABLE_ROWS=24 F3_FAMILY_ROWS=128 CH=1000 G=1 \
  bash check.sh "$work/p_15_3_9_0.json"
```

The compressed input is deliberately outside the default CI sample glob.
It does not change the checker, authorize a full fan-out, or close a rung.
