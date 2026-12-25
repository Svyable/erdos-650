# Two-machine check: open 3N, first failure at 17

This directory checks `KernelClosure.first_failure` (the open-3N first
failure at 17) without the checking machine ever receiving the proof's
source. The procedure is Andrew Sutherland's two-machine verification
protocol, <https://math.mit.edu/~drew/abc-lean/procedure/index.html>, as he
used it for the abc-lean and OpenAI BSD exports
(<https://math.mit.edu/~drew/openai-bsd/index.html>). Credit for the
mechanism is his. What follows adapts it to this repository's Lean
v4.33.1 workspace.

The check complements, and does not replace, the separate source-only
reproducibility test (rebuilding all 22,757 generated modules from source
on one machine).

## The statement

`challenge/Challenge.lean` imports only Mathlib (pinned at
`0df444a360eaa60ab8c11dca51a86af692955474`, the solution's own pin) and
states, with `sorry`:

```lean
theorem Erdos650.erdos_650.variants.open_three_first_failure :
    IsLeast {m : ℕ |
      sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
        ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
          (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
          (∀ i, a i ∣ b i)} < m} 17
```

The set inside `sSup` is formal-conjectures' definition of `f` for
Erdős 650 with the interval length `2 * N` replaced by `3 * N`. The
statement uses no definition from this repository, so the comparator has
nothing of ours to trust.

## Roles

| Role | Where | Receives | Trusted? |
|---|---|---|---|
| Build machine | GitHub Actions job `build-machine` | whole repo, preserved donor oleans | no |
| Check machine A | GitHub Actions jobs `statement`, `kernel-lean`, `kernel-nanoda` (each a fresh VM) | sparse checkout of `challenge/` and `check/` only, plus the export | yes |
| Check machine B | Claude's cloud container, inside a bubblewrap sandbox with no network and the repo hidden | `challenge/` and pinned tools; it could not receive the export (that environment cannot download Actions artifacts) | yes |

The build machine compiles `build/Solution.lean` (which restates the
challenge theorem and proves it with `KernelClosure.first_failure`),
then runs `lean4export Solution -- $(cat build/names-solution.txt)`. That
writes the named declarations and every declaration they depend on,
proofs included, as NDJSON. Only the compressed export and its SHA-256
leave the job. A bad export can only make a check fail: every kernel
rechecks every declaration, and the statement and axioms are compared
against the independently built challenge.

Each check job records the files in its working tree (`received-files.txt`)
and fails if anything outside `challenge/` and `check/` arrived. (List the
working tree, not `git ls-files`: under sparse checkout the index still
names every file in the repository.) The check jobs take the export from
the run named in `check/export-source.env` and refuse it unless both
published hashes match; the build machine reruns only on a manual dispatch
with `rebuild=true`.

## Checks

1. **Challenge built from source**, network cut, `LAKE_NO_CACHE=1`
   (Mathlib slice, 1,026 modules).
2. **Challenge export** with the same `lean4export`; its stderr must be
   empty.
3. **Statement match and axiom audit**: comparator v4.33.0 with
   `check/comparator-from-export.patch`. The patch only adds a mode that
   reads two export files instead of building and exporting itself; the
   comparison (`compareAt`), axiom audit (`checkAxioms`) and kernel replay
   (`runKernel`) are upstream's own code. Permitted axioms: `propext`,
   `Quot.sound`, `Classical.choice`.
4. **Kernel rechecks of the whole export**: the Lean v4.33.1 kernel
   (comparator `--kernel-only`) and nanoda (`nanoda_bin`, Nat and String
   extensions, same three axioms, unpermitted axioms a hard error).

Negative controls run on check machine B: a solution with a different
statement is rejected ("statement do not match"), and one proved from an
extra axiom is rejected ("Illegal axiom detected").

## Not run, and why

- **lean4lean**: at the current commit it replays `.olean` files, not
  export files, so it would have to receive the solution's build
  products. That breaks the two-machine rule, so it is not used here.
- **leanchecker `--from-export`, con-leche, con-ron, `lake comparator
  --solution-from-export`**: these ship with Lean v4.36 and later. This
  workspace is pinned to v4.33.1, and its export would need a separate
  check that a newer kernel reads v4.33 exports faithfully.
- **Separate network and cloud accounts** as in Sutherland's AWS scripts:
  check machine A runs on GitHub-hosted runners in the same repository's
  Actions, and network is cut with bubblewrap per command rather than at
  the VPC level.

## Making this the standard for major packages

For any package we treat as major (a Palomar submission, or a result
whose source is too large for a referee to rebuild):

1. Write a challenge project that imports only Mathlib at the solution's
   pin, states each theorem with `sorry`, and runs no code at compile
   time (no `#eval`, custom syntax, `native_decide`, plugins or
   `moreLeanArgs`). Have a person read it.
2. Add a `build/Solution.lean` wrapper and a names file (theorems,
   permitted axioms, and the kernel's built-in constants listed in
   `challenge/names.txt`).
3. Copy `.github/workflows/f3-two-machine.yml`, changing only the restore
   and compile steps of `build-machine`.
4. Publish the export's SHA-256 (compressed and uncompressed), the
   challenge files' SHA-256, the logs, and the tool pins in
   `check/pins.env`.
5. Anyone can then repeat the verdict from the published export without
   rebuilding the solution: build the challenge, export it, run the
   patched comparator and the kernels.

## Results (Dec 24–25, 2026)

Verdict: **EXACT WALL**. The statement match and axiom audit pass on a
machine that never received the solution source. Neither kernel recheck of
the exported closure finished within the 5 h 50 min limit of a
GitHub-hosted runner (4 cores, 16 GB RAM, 40 GB swap added).

| Step | Where | Received | Result |
|---|---|---|---|
| Solution compile + `#print axioms` | build machine, run 51647596144 | whole repo, donor oleans | `propext, Classical.choice, Quot.sound` |
| Export | same | same | 3,216,396,109 bytes, 36,597,282 lines, 1 h 39 min, 12.7 GB RSS |
| Export again | build machine, run 51655547519 | same | byte-identical (same SHA-256) |
| Challenge build from source, network cut | check machine A (run 51664554347, job `statement`) and check machine B | `challenge/`, `check/` only | pass (1,026 jobs; only warning is the `sorry`) |
| Challenge export | both | same | identical on both machines |
| Statement match + axiom audit | check machine A, job `statement` | `challenge/`, `check/`, the export | `STATEMENT_MATCH`, `AXIOMS_OK only [propext, Quot.sound, Classical.choice]` |
| Lean v4.33.1 kernel replay | check machine A, job `kernel-lean` | `check/`, the export | did not finish (cancelled at 5 h 50 min) |
| nanoda | check machine A, job `kernel-nanoda` (two runs) | `check/`, the export | did not finish (cancelled at 5 h 50 min, both runs) |

Hashes:

- `solution.ndjson`: `4551a8853a793f603d96714793ed2b782101afc4745fd4f9109b5e6bad2b38d5`
- `solution.ndjson.zst` (run 51647596144, artifact `f3-solution-export`, kept to 2027-03-24): `32b226f6c7f3abff06d0abb158c226f9da299be6f2638b67e6c960f8ca74e114`
- `challenge.ndjson`: `b8ca8c3d787b305c7cc4679583a65075ae923eeb0c0e592f019d3f38366ab2bd`
- Challenge files: see `challenge-sha256.txt` in the `statement-check-record` artifact of run 51664554347.

Check machine B could not receive the export: that environment cannot
download GitHub Actions artifacts. It ran the challenge build and export,
the toy pipeline and both negative controls.

The earlier archival kernel replay (run 51199875345) passed, but it reused
the donor oleans on one machine, so it is not part of this check.

### What remains

1. Rerun `kernel-nanoda` and `kernel-lean` on a check machine with more
   memory and time (at least 64 GB RAM, 16 or more cores, no 6-hour cap),
   from the published export and hashes above. Only `check/` and the export
   go to that machine.
2. lean4lean, once it can read export files; leanchecker `--from-export`,
   con-leche and con-ron once a v4.33 export can be fed to them faithfully.
3. The separate source-only reproducibility test.

For the standard: a Mathlib-scale closure export is about 3 GB, so plan
the check machine's memory and time before starting, and keep GitHub-hosted
runners for the statement match and axiom audit.
