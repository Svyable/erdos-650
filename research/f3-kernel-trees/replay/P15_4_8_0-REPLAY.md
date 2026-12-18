# P15_4_8_0 exact replay

This is one 16-label donor profile, not universal coverage.

- Tree: 663 nodes. Uncompressed SHA-256:
  `f1003329c5c98d98a06d43d9833a263cd295b271aa089c0b6953b104a0765c9a`.
- Replay: pinned Lean 4.33.1 / Mathlib 0df444a, warnings fatal.
  `TableData`, row and family checks, `Base`, `Subs`, `Q0`, `Root`,
  and `All` passed. Axiom audit: 8 required, 32 audited, standard only.
- `gzip -dc replay/p_15_4_8_0.json.gz > p_15_4_8_0.json`; pass that JSON
  to `check.sh` with `TABLE_ROWS=24 F3_FAMILY_ROWS=128 CH=350 G=4`.
