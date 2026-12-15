"""External feasibility experiment for LocalCuts.lean. Requires libz3.so.4.

The oracle is outside the Lean trust boundary. No status is imported by Lean.
The ctypes interface follows the f3-sixteen-symmetrized experiment.
"""
import argparse
import ctypes as C
from itertools import combinations
from multiprocessing import Pool
import time


def solve(script):
    z = C.CDLL("libz3.so.4")
    z.Z3_mk_config.restype = C.c_void_p
    z.Z3_mk_context.argtypes = [C.c_void_p]
    z.Z3_mk_context.restype = C.c_void_p
    z.Z3_del_config.argtypes = [C.c_void_p]
    z.Z3_del_context.argtypes = [C.c_void_p]
    z.Z3_eval_smtlib2_string.argtypes = [C.c_void_p, C.c_char_p]
    z.Z3_eval_smtlib2_string.restype = C.c_char_p
    cfg = z.Z3_mk_config()
    ctx = z.Z3_mk_context(cfg)
    z.Z3_del_config(cfg)
    try:
        return z.Z3_eval_smtlib2_string(ctx, script.encode()).decode().strip()
    finally:
        z.Z3_del_context(ctx)


def profiles():
    return [(l, m, n-l-m) for n in range(15, 0, -1)
            for l in range(n+1) for m in range(n-l+1)
            if l*m > n and m*(n-l-m) >= n]


def query(profile, timeout, weak=False, marks=None):
    l, m, r = profile
    n = l+m+r
    lines = ['(set-logic QF_LRA)', f'(set-option :timeout {timeout})']

    def add(s):
        lines.append('(assert '+s+')')

    def gap(i, j):
        return f'(- z{j} z{i})'

    coords = [f'z{i}' for i in range(n)]
    for x in coords:
        lines.append(f'(declare-const {x} Real)')
    for x, y in zip(['0']+coords, coords+['3']):
        add(f'(< {x} {y})')
    for i, v in [(l, 1), (l+m, 2)]:
        add(f'(<= z{i-1} {v})')
        add(f'(> z{i} {v})')

    # A step of length <= 1 cannot jump from L to R.
    edges = {(i,j): f'e{i}_{j}' for i,j in combinations(range(n), 2)
             if not (i < l and j >= l+m)}
    for e in edges.values():
        lines.append(f'(declare-const {e} Bool)')
    for (i, j), e in edges.items():
        terms = [f'(<= {gap(i,j)} 1)']
        for u, v, indices, op, end in [(i, j, range(i), '<=', 0),
                                      (j, i, range(j+1,n), '>=', 3)]:
            point = f'(- (* 2 z{u}) z{v})'
            # An exit on the right from the middle requires endpoints 1 and 2.
            exit_ok = u < l if end == 0 else (u >= l+m or (i,j) == (l-1,l+m-1))
            opts = [f'({op} {point} {end})'] if weak or exit_ok else []
            for k in indices:
                other = edges.get(tuple(sorted([u,k])))
                if other:
                    opts.append(f'(and {other} (= {point} z{k}))')
            terms.append('(or '+' '.join(opts)+')' if opts else 'false')
        add(f'(=> {e} (and {" ".join(terms)}))')

    for tag, cut, count in [('p', l, n+1), ('t', l+m, n)]:
        cells = {e: (tag if weak else '')+v for e,v in edges.items()
                 if e[0] < cut <= e[1]}
        if weak:
            for e, v in cells.items():
                lines.append(f'(declare-const {v} Bool)')
                add(f'(=> {v} {edges[e]})')
        add(f'((_ at-least {count}) '+' '.join(cells.values())+')')
        if not weak:
            add(f'((_ at-most {n+1}) '+' '.join(cells.values())+')')
        for a,b in combinations(cells, 2):
            # The remaining comparisons are strict by sorted order.
            if a[0] < b[0] and a[1] < b[1]:
                add(f'(=> (and {cells[a]} {cells[b]}) (distinct {gap(*a)} {gap(*b)}))')
    if marks is not None:
        for i, v in enumerate(marks):
            add(f'(= z{i} (/ {v} 1811))')
    return '\n'.join(lines+['(check-sat)'])


def job(args):
    profile, timeout, weak = args
    start = time.monotonic()
    result = solve(query(profile, timeout, weak))
    return profile, result, round(time.monotonic()-start, 2)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--weak', action='store_true')
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--timeout', type=int, default=1200000, help='milliseconds per cell')
    parser.add_argument('--emit', type=int, nargs=3)
    parser.add_argument('--controls-only', action='store_true')
    args = parser.parse_args()
    cells = profiles()
    if len(cells) != 83 or set(cells) != {
        (l,m,r) for l in range(16) for r in range(16) for m in range(16)
        if (n := l+m+r) < 16 and l*m >= n+1 and m*r >= n
    }:
        raise RuntimeError('profile inventory')
    if args.emit:
        if tuple(args.emit) not in cells:
            parser.error('inadmissible cell')
        print(query(tuple(args.emit), args.timeout, args.weak))
        return
    # The 17-label witness recorded in PR 62 and a one-unit perturbation.
    marks = [900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522]
    for expected in ['sat', 'unsat']:
        result = solve(query((6,4,6), args.timeout, args.weak, marks))
        if result != expected:
            raise RuntimeError(('control', expected, result))
        print('control', result, flush=True)
        marks[0] += 1
    if args.controls_only:
        return
    jobs = [(p, args.timeout, args.weak) for p in cells]
    with Pool(args.workers) as pool:
        results = {}
        for p, result, seconds in pool.imap_unordered(job, jobs):
            results[p] = result
            print(p, result, seconds, flush=True)
    if results != {p:'unsat' for p in cells}:
        raise RuntimeError({p:v for p,v in results.items() if v != 'unsat'})
    print('83 UNSAT (external SMT)')


if __name__ == '__main__':
    main()
