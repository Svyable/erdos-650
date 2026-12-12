# Build changes made in the port

`Solution/Port.lean` is a copy of Wouter van Doorn's
`ErdosProblem650.lean` from Woett/Lean-files (main, fetched 2026-12-11;
file header: Lean v4.28.0, Mathlib `8f9d9cff`), with an attribution
header added. To build against Lean/Mathlib `v4.35.0-rc2`:

- `import Mathlib` became the module header
  `module` / `public import Mathlib` / `@[expose] public section`.
- The trailing `#print axioms erdos_f_eq` was removed (the axiom audit
  for the registered theorems lives at the end of `Solution.lean` and
  runs in CI).
- Any further line changes forced by the newer Mathlib are listed below
  as they are made; none may change a statement or a definition's
  meaning.

The source repository has no license file (checked 2026-12-11); the
original authors retain all rights in the ported code.
