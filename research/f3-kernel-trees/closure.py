#!/usr/bin/env python3
"""Write Closure.lean: from the coverage theorem for every Hall profile with at
most NMAX marks (NMAX+1 labels), derive f3 m = m for every m <= NMAX+1 through
KernelBridge.  At NMAX = 15 it also derives the exact first failure,
IsLeast {m | f3 m < m} 17, from the 17-label obstruction.

usage: closure.py OUTDIR   (env F3_NMAX, default 15)
"""
import os, sys

M = int(os.environ.get('F3_NMAX', '15'))
assert 0 <= M <= 15
src = ['import Coverage', 'import KernelBridge', '',
    'set_option autoImplicit false', '', 'namespace KernelClosure', 'open Erdos650Three', '',
    f'/-- Every Hall profile with at most {M} marks is closed. -/',
    f'theorem covers : KernelBridge.Covers {M} :=',
    '  fun n L H hn hL hLH hH s x S => KernelCoverage.kernel_coverage n L H hn hL hLH hH s x S', '',
    f'/-- The pinned open-3N matching function is exact up to {M + 1}. -/',
    f'theorem f3_exact {{m : ℕ}} (hm : m ≤ {M + 1}) : f3 m = m :=',
    f'  KernelBridge.exact_of_closes {M} (by norm_num) covers hm', '']
names = ['KernelClosure.f3_exact']
if M == 15:
    src += ['/-- The first failure of the open-3N matching is exactly 17. -/',
        'theorem first_failure : IsLeast {m : ℕ | f3 m < m} 17 :=',
        '  KernelBridge.first_failure_of_closes covers', '']
    names.append('KernelClosure.first_failure')
src += ['end KernelClosure'] + [f'#print axioms {n}' for n in names] + ['']
open(f'{sys.argv[1]}/Closure.lean', 'w').write('\n'.join(src))
print(' '.join(names))
