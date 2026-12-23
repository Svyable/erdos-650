#!/usr/bin/env python3
"""Write Coverage.lean: one Lean theorem that every Hall profile with n <= 15
is closed.  Trivial profiles close by the counting bounds search_le_left /
search_le_right; every other profile must come from a built tree module
P<n>_<L>_<H>_<s>.All.  A missing module is a missing instance, so Lean
rejects Coverage.lean: green shard jobs alone never certify coverage.

usage: coverage.py OUTDIR [built profile names ...]
       coverage.py --required   (print the nontrivial profiles, one per line)

Set F3_MIRROR=1 to print only one representative of each nontrivial loose
reflection pair. All coverage obligations still appear in the Lean theorem.
Set F3_RANK_ONLY=1 to enumerate/build exactly F3_NMAX marks and write
Rank<N>.lean, producing a ClosesRank theorem compatible with RungApex.lean.
"""
import sys

import os
MIRROR = os.environ.get('F3_MIRROR') == '1'
NMAX = int(os.environ.get('F3_NMAX', '15'))  # 15 marks = 16 labels
RANK_ONLY = os.environ.get('F3_RANK_ONLY') == '1'
NAMESPACE = f'KernelRank{NMAX}' if RANK_ONLY else 'KernelCoverage'

def tuples():
    for n in ([NMAX] if RANK_ONLY else range(NMAX + 1)):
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

def mate(n, L, H, s):
    return n, n-H, n-L, s

def representatives():
    for t in required():
        if not MIRROR or t[3] or t <= mate(*t):
            yield t

def main():
    if sys.argv[1] == '--required':
        for t in representatives(): print(*t)
        return
    outdir, built = sys.argv[1], set(sys.argv[2:])
    b = lambda s: 'true' if s else 'false'
    imps = [f'import {nm}.All' for nm in sorted(built & {name(*t) for t in required()})]
    inst, missing = [], []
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
                inst.append(head + f'm sr => {nm}.closed m sr⟩')
            elif MIRROR and s == 0 and name(*mate(*t)) in built:
                donor = name(*mate(*t))
                inst.append(head + f'm sr => refuteLooseMirror (n := {n}) (L := {L}) (H := {H}) (T := {T}) (fun _ _ dm ds => {donor}.closed dm ds) _ _ m sr⟩')
            else:
                missing.append(nm)
    src = ['import TreeSound'] + (['import RungApex'] if RANK_ONLY else []) + (['import PacketMirror'] if MIRROR else []) + imps + ['',
        'set_option autoImplicit false', 'set_option maxHeartbeats 0',
        f'namespace {NAMESPACE}', 'open KernelTree PacketSixteen', '',
        '/-- Every model of a full-size search on this profile is contradictory. -/',
        'def Closes (n L H : ℕ) (s : Bool) : Prop :=',
        '  ∀ (x : ℕ → ℤ) (S : Finset PacketSixteen.Block), Model x n L H s S →',
        '    Search n L H s (if s then n else n + 1) S → False', '',
        'class Closed (n L H : ℕ) (s : Bool) : Prop where',
        '  out : Closes n L H s', ''] + inst + ['',
        ('/-- Close every Hall profile at this exact mark count. -/' if RANK_ONLY else
         '/-- All Hall profiles up to sixteen labels, with the exact size bound. -/'),
        f'theorem kernel_coverage (n L H : ℕ) (hn : n {"=" if RANK_ONLY else "≤"} {NMAX}) (hL : 0 < L) (hLH : L < H)',
        '    (hH : H < n) (s : Bool) : Closes n L H s := by',
        ('  subst n\n  interval_cases H <;> interval_cases L <;> cases s <;>' if RANK_ONLY else
         '  interval_cases n <;> interval_cases H <;> interval_cases L <;> cases s <;>'),
        '    exact Closed.out', '',
        f'end {NAMESPACE}', f'#print axioms {NAMESPACE}.kernel_coverage', '']
    if RANK_ONLY:
        src[-3:-3] = [
            f'theorem closes_rank : KernelBridge.ClosesRank {NMAX} :=',
            f'  fun L H hL hLH hH s => kernel_coverage {NMAX} L H (by decide) hL hLH hH s',
            f'#print axioms {NAMESPACE}.closes_rank', '']
    target = f'Rank{NMAX}' if RANK_ONLY else 'Coverage'
    open(f'{outdir}/{target}.lean', 'w').write('\n'.join(src))
    print(f'{len(required())} nontrivial profiles, {len(missing)} without a module')
    if missing: print('missing:', ' '.join(missing))

if __name__ == '__main__':
    main()

