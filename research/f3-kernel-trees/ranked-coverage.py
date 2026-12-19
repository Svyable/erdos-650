#!/usr/bin/env python3
"""Emit Lean coverage for one mark count, using strict and loose reflections.

List sufficient donor profiles: ranked-coverage.py N --required
Plan missing donor orbits: ranked-coverage.py N --remaining [checked donors ...]
Build the dispatcher: ranked-coverage.py N OUTDIR [built Pn_L_H_s names ...]

Lean rejects dispatchers lacking a required certificate. This script is not
trusted: counted, reflected and directly checked profiles are all Lean proofs.
"""
import argparse
import sys
from pathlib import Path


def bounds(t):
    n, l, h, s = t
    return (n if s else n + 1), l * (h - l - s), (h - l) * (n - h)


def count_side(t):
    target, left, right = bounds(t)
    return 'left' if left < target else 'right' if right < target else None


def mirror(t):
    n, l, h, s = t
    if s and l < 2:
        return None
    return n, n - h + s, n - l + s, s


def name(t):
    return 'P{}_{}_{}_{}'.format(*t)


def missing_orbits(cases, built):
    """One independent job per unresolved reflection orbit; list both orientations."""
    pending = set()
    for t in cases:
        m = mirror(t)
        if count_side(t) is not None or (t[3] and m and count_side(m) is not None):
            continue
        if name(t) in built or (m and name(m) in built):
            continue
        pending.add(t)
    return sorted({tuple(sorted({t, mirror(t)} & pending)) for t in pending},
                  key=lambda orbit: (-len(orbit), orbit))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int, choices=range(16))
    p.add_argument('out', nargs='?', type=Path)
    p.add_argument('built', nargs='*')
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--required', action='store_true')
    mode.add_argument('--remaining', nargs='*', metavar='CHECKED_DONOR')
    a = p.parse_args()
    n = a.n
    cases = [(n, l, h, s) for h in range(n) for l in range(1, h) for s in (0, 1)]
    if a.required:
        for t in cases:
            m = mirror(t)
            if count_side(t) is None and (m is None or (count_side(m) is None and t <= m)):
                print(*t)
        return
    if a.remaining is not None:
        if a.out is not None or a.built:
            p.error('--remaining does not take OUTDIR')
        built = set(a.remaining)
        invalid = built - {name(t) for t in cases}
        if invalid:
            p.error('unknown profile(s): ' + ' '.join(sorted(invalid)))
        orbits = missing_orbits(cases, built)
        for orbit in orbits:
            print(' '.join(map(name, orbit)))
        print(f'{sum(map(len, orbits))} missing obligations, '
              f'{len(orbits)} independent donor jobs', file=sys.stderr)
        return
    if a.out is None:
        p.error('OUTDIR is required')
    imports, inst, missing = set(), [], []
    built = set(a.built)
    for t in cases:
        _, l, h, s = t
        strict = 'true' if s else 'false'
        side, m = count_side(t), mirror(t)
        if side is not None:
            term = f'liftProfile (fun _ _ _ sr => absurd (search_le_{side} sr) (by decide))'
        elif s and m is not None and (ms := count_side(m)) is not None:
            inj = 'inl' if ms == 'left' else 'inr'
            term = f'fun _ _ _ _ r z => r.closeViaStrictCount (by decide) z (Or.{inj} (by decide))'
        elif name(t) in built:
            imports.add(name(t))
            term = f'liftProfile (fun _ _ m sr => {name(t)}.closed m sr)'
        elif m is not None and name(m) in built:
            donor = name(m)
            imports.add(donor)
            if s:
                term = f'fun _ _ _ _ r z => r.closeViaStrictMirror (by decide) z (fun _ _ dm ds => {donor}.closed dm ds)'
            else:
                term = f'liftProfile (refuteLooseMirror (n := {n}) (L := {l}) (H := {h}) (T := {n+1}) (fun _ _ dm ds => {donor}.closed dm ds))'
        else:
            missing.append(name(t))
            continue
        inst += [f'instance : Closed {l} {h} {strict} :=', f'  ⟨{term}⟩']
    namespace = f'KernelRankedRank{n}'
    src = ['import RankedRung', 'import PacketMirror'] + [f'import {nm}.All' for nm in sorted(imports)]
    src += ['set_option autoImplicit false', 'set_option maxHeartbeats 0',
            f'namespace {namespace}', 'open KernelBridge KernelTree PacketSixteen',
            'class Closed (L H : ℕ) (s : Bool) : Prop where',
            f'  out : RankedClosesProfile {n} L H s'] + inst + [
            f'theorem closes_rank : RankedClosesRank {n} := by',
            '  intro L H hL hLH hH s',
            '  interval_cases H <;> interval_cases L <;> cases s <;> exact Closed.out',
            f'end {namespace}', f'#print axioms {namespace}.closes_rank', '']
    (a.out / f'RankedRank{n}.lean').write_text('\n'.join(src), encoding='utf-8')
    print(f'{len(cases) - len(missing)}/{len(cases)} cases emitted, {len(missing)} missing (Lean has final say)')
    if missing:
        print('missing:', ' '.join(missing))


if __name__ == '__main__':
    main()
