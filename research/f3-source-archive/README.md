# First failure at 17 for open 3N matching

This source archive targets KernelClosure.first_failure in FirstFailure.lean.
The generating repository is Svyable/erdos-650 at c721fce9ce89b2b5ef8a6f5d9f8f25e79bd0c667.
[Workflow 50579422593](https://github.com/Svyable/erdos-650/actions/runs/50579422593)
compiled the final statement and audited its dependencies. The assembly used
generated sources and compiled modules from several prior jobs.
Credit belongs to the contributors recorded in that history, including the
AI-assisted proof and certificate generation described in the repository.

The recovery script downloads the preserved wrapper artifacts
(preserved-50578012427-*, expires 2027-03-22; same pins as
research/f3-fresh/inputs.json), verifies each inner ZIP against the
SHA-256 pin in inputs.json (wrapper SHA256SUMS and PROVENANCE.txt must
agree), and reads only Lean sources from those inner archives. The
original assembly-run ids/digests remain in inputs.json for provenance. It walks ordinary one-line module
imports starting at FirstFailure and requires all 26 donor roots to be reachable.
It does not elaborate Lean. The order file is a replay aid, not proof evidence.

## Replay from the extracted directory

Use Lean v4.33.1 and mathlib4 at 0df444a360eaa60ab8c11dca51a86af692955474.
Start with the pinned Mathlib Lake environment active and its imports built.
Allow substantial CPU, memory and disk for the generated proofs. The following
serial reference build stops on the first error.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r f; do
  lean -DwarningAsError=true -o "${f%.lean}.olean" "$f"
done < order.txt
printf 'import FirstFailure\n#print axioms KernelClosure.first_failure\n' | lean --stdin
```

Check the final report for standard axioms only. Independent replay, a
statement comparison and a license review are separate steps before registry
submission. The preserved wrappers expire 2027-03-22, so retain the
generated tarball and its digest. The Actions copy is temporary. Note
the tarball embeds inputs.json and this README, so its digest differs
from the originally published caf09f49... tarball after the preserved
repoint; the invariant is the .lean closure (order.txt / SHA256SUMS).
