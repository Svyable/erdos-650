#!/usr/bin/env python3
"""Write Coverage.lean: one Lean theorem that every Hall profile with n <= 15
is closed.  Trivial profiles close by the counting bounds search_le_left /
search_le_right; every other profile must come from a built tree module
P<n>_<L>_<H>_<s>.All.  A missing module is a missing instance, so Lean
rejects Coverage.lean: green shard jobs alone never certify coverage.

usage: coverage.py OUTDIR [built profile names ...]
       coverage.py --required   (print the nontrivial profiles, one per line)
"""
import sys

import os
NMAX = int(os.environ.get('F3_NMAX', '15'))  # 15 marks = 16 labels

def tuples():
    for n in range(NMAX + 1):
        for H in range(n):
            for L in range(1, H):
                for s in (0, 1):
                    yield n, L, H, s

def bounds(n, L, H, s):
    T = n if s else n + 1
    return T, L * (H - L - s), (H - L) * (n - H)

def name(n, L, H, s): return f'P{n}_{L}_{H}_{s}'

def required():
    out = []
    for t in tuples():
        T, lk, rk = bounds(*t)
        if min(lk, rk) >= T: out.append(t)
    return out

def main():
    if sys.argv[1] == '--required':
        for t in required(): print(*t)
        return
    outdir, built = sys.argv[1], set(sys.argv[2:])
    b = lambda s: 'true' if s else 'false'
    imps, inst = [], []
    for t in tuples():
        n, L, H, s = t
        T, lk, rk = bounds(*t)
        head = f'instance : Closed {n} {L} {H} {b(s)} :=\n  ⟨fun _ _ '
        if lk < T:
            inst.append(head + '_ sr => absurd (search_le_left sr) (by decide)⟩')
        elif rk < T:
            inst.append(head + '_ sr => absurd (search_le_right sr) (by decide)⟩')
        else:
            nm = name(*t)
            if nm in built:
                imps.append(f'import {nm}.All')
                inst.append(head + f'm sr => {nm}.closed m sr⟩')
    src = ['import TreeSound'] + imps + ['',
        'set_option autoImplicit false', 'set_option maxHeartbeats 0',
        'namespace KernelCoverage', 'open KernelTree PacketSixteen', '',
        '/-- Every model of a full-size search on this profile is contradictory. -/',
        'def Closes (n L H : ℕ) (s : Bool) : Prop :=',
        '  ∀ (x : ℕ → ℤ) (S : Finset PacketSixteen.Block), Model x n L H s S →',
        '    Search n L H s (if s then n else n + 1) S → False', '',
        'class Closed (n L H : ℕ) (s : Bool) : Prop where',
        '  out : Closes n L H s', ''] + inst + ['',
        '/-- All Hall profiles up to sixteen labels, with the exact size bound. -/',
        f'theorem kernel_coverage (n L H : ℕ) (hn : n ≤ {NMAX}) (hL : 0 < L) (hLH : L < H)',
        '    (hH : H < n) (s : Bool) : Closes n L H s := by',
        '  interval_cases n <;> interval_cases H <;> interval_cases L <;> cases s <;>',
        '    exact Closed.out', '',
        'end KernelCoverage', '#print axioms KernelCoverage.kernel_coverage', '']
    open(f'{outdir}/Coverage.lean', 'w').write('\n'.join(src))
    missing = [name(*t) for t in required() if name(*t) not in built]
    print(f'{len(required())} nontrivial profiles, {len(missing)} without a module')
    if missing: print('missing:', ' '.join(missing))

if __name__ == '__main__':
    main()
