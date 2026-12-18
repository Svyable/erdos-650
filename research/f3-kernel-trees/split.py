import json, sys, os
sys.setrecursionlimit(100000)
CH = int(os.environ.get('CH', '8000'))

def bok(n, H, i, u):
    out = []
    for j in range(H, n):
        out.append((i,u,j,i,u,j))
        for v in range(u+1, H):
            out.append((i,u,v,u,v,j))
            if i > 0 and j+1 < n:
                for t in range(u+1, v): out.append((i,u,t,t,v,j))
    return out

def ordB(i,t,j,a,b,c):
    return ((not(i<=a and j<=c)) or t<=b) and ((not(i<=a and j<=c and t==b)) or (i==a and j==c))
def tc(x,y): return ordB(*x,*y) and ordB(*y,*x)
def compat(b,e):
    if (b[0],b[1])==(e[0],e[1]) or (b[4],b[5])==(e[4],e[5]): return False
    return tc(b[0:3],e[0:3]) and tc(b[0:3],e[3:6]) and tc(b[3:6],e[0:3]) and tc(b[3:6],e[3:6])
kl = lambda b: b[0]*64+b[1]
kr = lambda b: b[4]*64+b[5]

def vertices(d):
    n,H = d['n'], d['H']
    bs = [b for k in d['keys'] for b in bok(n, H, *k)]
    V = []
    for v,b in enumerate(bs):
        adj=kal=kar=lm=rm=0
        for w in range(v+1, len(bs)):
            e = bs[w]
            if compat(b,e): adj|=1<<w; kal|=1<<kl(e); kar|=1<<kr(e)
            if kl(e)==kl(b): lm|=1<<w
            if kr(e)==kr(b): rm|=1<<w
        V.append((b,adj,kal,kar,lm,rm))
    return V

def split(d, V, start=0):
    toks = d['toks']; pos = [0]
    subs = []; pieces = []
    def rd():
        t = toks[pos[0]]; pos[0] += 1; return t
    def rec(k, P, C, KL, KR, root=False):
        st = (k, tuple(P), C, KL, KR)
        t = rd()
        if t == 0:
            v = k
            while not (C >> v) & 1: v += 1
            b,adj,kal,kar,lm,rm = V[v]
            a, na = rec(v+1, [b]+P, C & adj, KL & kal, KR & kar)
            C2 = C ^ (1 << v)
            KL2 = KL ^ (1 << kl(b)) if (C2 & lm) == 0 and (KL >> kl(b)) & 1 else KL
            KR2 = KR ^ (1 << kr(b)) if (C2 & rm) == 0 and (KR >> kr(b)) & 1 else KR
            c, nc = rec(v+1, P, C2, KL2, KR2)
            out = [0] + a + c; nodes = 1 + na + nc
        elif t in (1, 2):
            q = rd(); out = [t, q] + [rd() for _ in range(q)]; nodes = 1
        elif t == 7:
            q = rd(); ls = [rd() for _ in range(q)]
            r = rd(); rs = [rd() for _ in range(r)]
            out = [7, q, *ls, r, *rs]; nodes = 1
        elif t == 3:
            m = rd(); out = [3, m] + [rd() for _ in range(2*m)]; nodes = 1
        elif t == 4:
            out = [4] + [rd() for _ in range(3)]; m = rd(); out += [m] + [rd() for _ in range(2*m)]; nodes = 1
        elif t == 6:
            out = [6]; nodes = 1
        else:
            raise Exception('bad token %d at %d' % (t, pos[0]))
        if not root and nodes > CH:
            subs.append(st); pieces.append(out)
            return [5, len(subs)-1], 1
        return out, nodes
    Vn = len(V)
    KL0 = 0; KR0 = 0
    for x in V[start:]: KL0 |= 1 << kl(x[0]); KR0 |= 1 << kr(x[0])
    root, _ = rec(start, [], (1 << Vn) - (1 << start), KL0, KR0, root=True)
    assert pos[0] == len(toks)
    return subs, pieces, root

def chunks(toks):
    out = []
    for a in range(0, len(toks), 64):
        c = 0
        for t in reversed(toks[a:a+64]):
            assert t < 65535
            c = c*65536 + (t+1)
        out.append(c)
    return 'List Nat := [' + ',\n  '.join(map(str, out)) + ']'

def blk(b): return '⟨' + ','.join(map(str, b)) + '⟩'

def main(path, outroot):
    d = json.load(open(path))
    parent_path = os.environ.get('SUFFIX_PARENT')
    shared, start = None, 0
    if parent_path:
        parent = json.load(open(parent_path))
        if parent['s'] or not d['s'] or any(parent[k] != d[k] for k in ('n', 'L', 'H')):
            raise ValueError('suffix reuse requires the loose sibling')
        pk, dk = parent['keys'], d['keys']
        offset = len(pk) - len(dk)
        if offset < 0 or pk[offset:] != dk:
            raise ValueError('strict key list is not the loose suffix')
        start = sum(len(bok(d['n'], d['H'], *k)) for k in pk[:offset])
        shared = 'P' + os.path.basename(parent_path)[2:-5]
        V = vertices(parent)
    else:
        V = vertices(d)
    subs, pieces, root = split(d, V, start)
    name = 'P' + os.path.basename(path)[2:-5]
    os.makedirs(f'{outroot}/{name}', exist_ok=True)
    s = 'true' if d['s'] else 'false'
    keys = ','.join(f'({i},{u})' for i,u in d['keys'])
    G = int(os.environ.get('G', '8'))
    rows_per_file = int(os.environ.get('TABLE_ROWS', '0'))
    if rows_per_file < 0:
        raise ValueError('TABLE_ROWS must be nonnegative')
    header = f'set_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
    table = [f'import TreeDefs\n{header}',
        f'def p : Prof := ⟨{d["n"]},{d["L"]},{d["H"]},{s}⟩',
        f'def keys : List (Nat × Nat) := [{keys}]',
        'def vs : List Vtx := [' + ',\n  '.join(f'⟨{blk(b)},{a},{c},{e},{f},{g}⟩' for b,a,c,e,f,g in V) + ']']
    table_files = []
    if shared:
        base = [f'import {shared}.Base', header,
            f'def p : Prof := ⟨{d["n"]},{d["L"]},{d["H"]},{s}⟩',
            f'def keys : List (Nat × Nat) := [{keys}]',
            f'abbrev vs := {shared}.vs',
            'theorem keysOK : keysComplete p keys = true := by decide +kernel',
            f'theorem suffixOK : blocksEq (vs.drop {start}) (blocksOf p keys) = true := by decide +kernel',
            'theorem tableShared : tableOK 0 vs = true :=',
            f'  (Bool.and_eq_true_iff.mp {shared}.vok).2']
    elif rows_per_file:
        open(f'{outroot}/{name}/TableData.lean','w').write('\n'.join(
            table + [f'end {name}\n']))
        table_files.append('TableData')
        starts = list(range(0, len(V), rows_per_file))
        base = [f'import {name}.TableData']
        for r, st in enumerate(starts):
            fn = f'TableRows{r}'
            ln = min(rows_per_file, len(V)-st)
            table_files.append(fn)
            base.append(f'import {name}.{fn}')
            with open(f'{outroot}/{name}/{fn}.lean','w') as out:
                out.write(f'import {name}.TableData\n{header}'
                    f'theorem tableRows{r} : tablePrefixOK {st} {ln} (vs.drop {st}) = true := '
                    f'by decide +kernel\nend {name}\n')
        base += [header, 'theorem vok : vtxsOK p keys vs = true := by',
            '  unfold vtxsOK', '  apply Bool.and_eq_true_iff.mpr',
            '  refine ⟨by decide +kernel, ?_⟩',
            f'  have suffix{len(starts)} : tableOK {len(V)} (vs.drop {len(V)}) = true := by decide +kernel']
        for r, st in reversed(list(enumerate(starts))):
            ln = min(rows_per_file, len(V)-st)
            base += [f'  have suffix{r} : tableOK {st} (vs.drop {st}) = true := by',
                f'    refine tableOK_of_prefix_drop {st} {ln} _ tableRows{r} ?_',
                f'    rw [List.drop_drop]', f'    exact suffix{r+1}']
        base += ['  exact suffix0']
    else:
        base = table + ['theorem vok : vtxsOK p keys vs = true := by decide +kernel']
    base += [f'end {name}\n']
    open(f'{outroot}/{name}/Base.lean','w').write('\n'.join(base))
    open(f'{outroot}/{name}/Subs.lean','w').write(
        f'import {name}.Base\nset_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
        'def subs : List St := [' + ',\n  '.join(f'⟨{k},[{",".join(blk(b) for b in P)}],{C},{KL},{KR}⟩' for k,P,C,KL,KR in subs) + ']\n'
        f'theorem subs_len : subs.length = {len(subs)} := by decide +kernel\nend {name}\n')
    files = []
    for g0 in range(0, len(pieces), G):
        fn = f'Q{g0//G}'; files.append(fn)
        body = [f'import {name}.Subs\nset_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n']
        for j in range(g0, min(g0+G, len(pieces))):
            body.append(f'def d{j} : {chunks(pieces[j])}\n'
                f'theorem ok{j} : pieceOK p vs subs {j} d{j} = true := by decide +kernel\n')
        body.append(f'end {name}\n')
        open(f'{outroot}/{name}/{fn}.lean','w').write('\n'.join(body))
    root_check = f'rootSuffixOK p {start} vs subs dr' if shared else 'rootOK p vs subs dr'
    sound = 'profile_suffix_sound (by decide) keysOK suffixOK tableShared' if shared else 'profile_sound (by decide) vok'
    open(f'{outroot}/{name}/Root.lean','w').write(
        f'import {name}.Subs\nset_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
        f'def dr : {chunks(root)}\n'
        f'theorem okr : {root_check} = true := by decide +kernel\nend {name}\n')
    imps = ''.join(f'import {name}.{fn}\n' for fn in files)
    cases = ''.join(f'    | {j}, _ => ⟨d{j}, ok{j}⟩\n' for j in range(len(pieces)))
    open(f'{outroot}/{name}/All.lean','w').write(
        f'import TreeSound\nimport {name}.Root\n{imps}set_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
        f'theorem pieces : ∀ j < subs.length, ∃ d, pieceOK p vs subs j d = true := by\n'
        f'  rw [subs_len]\n  exact fun j hj => match j, hj with\n{cases}'
        f'    | _ + {len(pieces)}, h => absurd h (by omega)\n'
        f'theorem closed {{x : ℕ → ℤ}} {{S : Finset PacketSixteen.Block}}\n'
        f'    (model : PacketSixteen.Model x p.n p.L p.H p.s S)\n'
        f'    (search : PacketSixteen.Search p.n p.L p.H p.s p.T S) : False :=\n'
        f'  {sound} pieces okr model search\nend {name}\n'
        f'#print axioms {name}.closed\n')
    # modules in dependency order; Q files and Root are independent of each other
    with open(f'{outroot}/{name}/modules.txt','w') as mf:
        mf.write('\n'.join([f'{name}/{fn}' for fn in table_files] + [f'{name}/Base', f'{name}/Subs'] + [f'{name}/{fn}' for fn in files] + [f'{name}/Root', f'{name}/All']) + '\n')
    print(name, len(V), len(pieces), len(files), len(root))

if __name__ == '__main__':
    for f in sys.argv[2:]: main(f, sys.argv[1])
