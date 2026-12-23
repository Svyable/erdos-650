# Erdős 650 open-3N: middle-third lemma

New definition / proper tokens: **middle-third hit** + **equal-step run**.
Normalized window `(0,3N)`, middle third `(N,2N)`, AP steps `0<d≤N`,
arbitrary phase.

THEOREM (core-only Lean, standard axioms): `middle_hit_neighbors`,
`equal_step_run_compare(_strict)`, `run_span_lt`, `two_runs_eliminate`
(`|k(d-e)|<N`). Soundness core under standalone verification
`f₃(m)=m (m≤16)`, `f₃(17)=16` (computational, independently rerun).
Does not replay 910-profile search. Open-3N only; original 2N untouched.
No Palomar submission.
