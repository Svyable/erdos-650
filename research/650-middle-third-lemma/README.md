# Erdős 650 open-3N: middle-third lemma and uniform period bound

New definition / proper tokens: **middle-third hit** + **equal-step run**.
Normalized window `(0,3N)`, middle third `(N,2N)`, AP steps `0<d≤N`,
arbitrary phase.

## Middle-third lemma (`MiddleThirdLemma.lean`)

THEOREM (core-only Lean, standard axioms): `middle_hit_neighbors`,
`equal_step_run_compare(_strict)`, `run_span_lt`, `two_runs_eliminate`
(`|k(d-e)|<N`). Soundness core under standalone verification
`f₃(m)=m (m≤16)`, `f₃(17)=16` (computational, independently rerun).
Does not replay 910-profile search. Open-3N only; original 2N untouched.
No Palomar submission.

## Uniform period bound (`UniformPeriodBound.lean`)

**Verdict: FALSIFIER** of a uniform offset-search modulus, with a
certified step-class elimination theorem and an exact remaining wall.

PR #170 compactifies a *fixed* label list to `lcm` residues. Combined
with PR #171:

- THEOREM: `joint_minimal_period` (minimal joint-phase period is `lcm`);
  `k_middle_class_bound` (`k`-middle-active steps satisfy `d ≤ ⌊(N-1)/k⌋`);
  `two_runs_eliminate`; `large_step_no_middle_run`.
- FALSIFIER: `consecutive_minimal_period` + `no_uniform_period_bound`.
  Family `{N-1, N}` has minimal period `N(N-1)`, unbounded, and `> 3N`
  for every `N ≥ 5`. Both labels satisfy `2d ≥ N`, so 2-step middle-third
  runs never fire. The 17-label witness (`N=1811`, every label `≥ 1361`)
  is entirely in that evasion regime; its `lcm` has 165 bits.
- EXACT WALL: `wall_large_steps_unbounded`. A uniform modulus for deciding
  `f₃` still needs a bound on the joint phase of labels with `k·d ≥ N`.
  PR #170 + PR #171 do not supply that bound. Open-3N standalone scope;
  not a 910-profile replay; no Palomar claim.

Check: `python3 check_middle_third.py` and `python3 check_uniform_period.py`
(also under `python3 -O`). Lean: `lean -DwarningAsError=true` on each
`.lean` file, core-only Lean 4.36.
