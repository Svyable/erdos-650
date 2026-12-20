#!/usr/bin/env python3
"""Write Closure.lean: from the coverage theorem for every Hall profile with at
most NMAX marks (NMAX+1 labels), derive f3 m = m for every m <= NMAX+1 through
KernelBridge.  At NMAX = 15 it also derives the exact first failure,
IsLeast {m | f3 m < m} 17, from the 17-label obstruction.

usage: closure.py OUTDIR   (env F3_NMAX, default 15)
F3_COMPOSE_RANKS=1 uses Coverage built with F3_NMAX=13, plus Rank14
and Rank15 generated independently by coverage.py with F3_RANK_ONLY=1.
F3_COMPOSE_RANKED=1 uses Coverage at NMAX-2, the ordinary Rank(NMAX-1)
and RankedRank(NMAX) from ranked-coverage.py. This enables strict reflection
at the last rung without requiring a new build of lower-rank profiles.
F3_COMPOSE_RANKED_LOWER=1 (with F3_COMPOSE_RANKED=1) also permits strict
reflection at the penultimate rung; that mode imports RankedRank(NMAX-1).
F3_RANKED=NMAX+1 uses Coverage at NMAX and RankedRank(NMAX+1) (built by
check.sh with the same F3_RANKED), giving f3 m = m for m <= NMAX+2.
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
ordinary = os.environ.get('F3_COMPOSE_RANKS') == '1'
ranked = os.environ.get('F3_COMPOSE_RANKED') == '1'
ranked_lower = os.environ.get('F3_COMPOSE_RANKED_LOWER') == '1'
if ranked_lower and not ranked:
    sys.exit('F3_COMPOSE_RANKED_LOWER requires F3_COMPOSE_RANKED=1')
if ranked and (ordinary or M < 2):
    sys.exit('F3_COMPOSE_RANKED requires F3_NMAX >= 2 and no F3_COMPOSE_RANKS')
if ordinary:
    if M != 15:
        sys.exit('F3_COMPOSE_RANKS requires F3_NMAX=15')
    src[1:2] = ['import Rank14', 'import Rank15']
    start = src.index(f'theorem covers : KernelBridge.Covers {M} :=')
    src[start] += ' by'
    src[start + 1:start + 2] = [
        '  have lower : KernelBridge.Covers 13 :=',
        '    fun n L H hn hL hLH hH s x S =>',
        '      KernelCoverage.kernel_coverage n L H hn hL hLH hH s x S',
        '  exact KernelBridge.covers_succ 14',
        '    (KernelBridge.covers_succ 13 lower KernelRank14.closes_rank)',
        '    KernelRank15.closes_rank',
    ]
if ranked:
    lower_import = f'RankedRank{M - 1}' if ranked_lower else f'Rank{M - 1}'
    lower_step = (f'(KernelBridge.ranked_covers_succ {M - 2} lower.ranked '
                  f'KernelRankedRank{M - 1}.closes_rank)' if ranked_lower else
                  f'(KernelBridge.covers_succ {M - 2} lower KernelRank{M - 1}.closes_rank).ranked')
    src = [
        'import Coverage',
        f'import {lower_import}',
        f'import RankedRank{M}',
        '',
        'set_option autoImplicit false',
        '',
        'namespace KernelClosure',
        'open Erdos650Three',
        '',
        f'theorem ranked_covers : KernelBridge.RankedCovers {M} := by',
        f'  have lower : KernelBridge.Covers {M - 2} :=',
        '    fun n L H hn hL hLH hH s x S =>',
        '      KernelCoverage.kernel_coverage n L H hn hL hLH hH s x S',
        f'  exact KernelBridge.ranked_covers_succ {M - 1}',
        f'    {lower_step}',
        f'    KernelRankedRank{M}.closes_rank',
        '',
        f'/-- The pinned open-3N matching function is exact up to {M + 1}. -/',
        f'theorem f3_exact {{m : ℕ}} (hm : m ≤ {M + 1}) : f3 m = m :=',
        f'  KernelBridge.exact_of_ranked_closes {M} (by norm_num) ranked_covers hm',
        '',
    ]
top = os.environ.get('F3_RANKED')
if top:
    # Ordinary coverage through M marks, then the ranked rung RankedRank(M+1).
    R = int(top)
    if R != M + 1 or R > 15 or ordinary or ranked:
        sys.exit('F3_RANKED must equal F3_NMAX+1 (at most 15), without other compose modes')
    src = [
        'import Coverage',
        f'import RankedRank{R}',
        '',
        'set_option autoImplicit false',
        '',
        'namespace KernelClosure',
        'open Erdos650Three',
        '',
        f'/-- Ordinary coverage through {M} marks and the ranked {R}-mark rung. -/',
        f'theorem ranked_covers : KernelBridge.RankedCovers {R} := by',
        f'  have lower : KernelBridge.Covers {M} :=',
        '    fun n L H hn hL hLH hH s x S =>',
        '      KernelCoverage.kernel_coverage n L H hn hL hLH hH s x S',
        f'  exact KernelBridge.ranked_covers_succ {M} lower.ranked KernelRankedRank{R}.closes_rank',
        '',
        f'/-- The pinned open-3N matching function is exact up to {R + 1}. -/',
        f'theorem f3_exact {{m : ℕ}} (hm : m ≤ {R + 1}) : f3 m = m :=',
        f'  KernelBridge.exact_of_ranked_closes {R} (by norm_num) ranked_covers hm',
        '',
    ]
    ranked = True
    M = R
names = ['KernelClosure.f3_exact']
if ranked:
    names.insert(0, 'KernelClosure.ranked_covers')
if M == 15:
    src += ['/-- The first failure of the open-3N matching is exactly 17. -/',
        'theorem first_failure : IsLeast {m : ℕ | f3 m < m} 17 :=',
        ('  KernelBridge.first_failure_of_ranked_closes ranked_covers' if ranked
         else '  KernelBridge.first_failure_of_closes covers'), '']
    names.append('KernelClosure.first_failure')
src += ['end KernelClosure'] + [f'#print axioms {n}' for n in names] + ['']
open(f'{sys.argv[1]}/Closure.lean', 'w').write('\n'.join(src))
print(' '.join(names))
