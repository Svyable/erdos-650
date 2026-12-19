import sys
sys.set_int_max_str_digits(0)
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
        adj = 0
        for w,e in enumerate(bs):
            if w != v and compat(b,e): adj |= 1<<w
        V.append((b,adj))
    return V

def maximal_families(families):
    """Reuse an existing superset; never invent a new family."""
    kept, by_vertex = [], {}
    redirect = [None] * len(families)
    for i in sorted(range(len(families)), key=lambda i: (-len(families[i]), i)):
        f = families[i]
        mask = sum(1 << v for v in f)
        start = min(f, key=lambda v: len(by_vertex.get(v, ())), default=None)
        choices = by_vertex.get(start, ()) if start is not None else range(len(kept))
        witness = next((j for j in choices if mask & kept[j][1] == mask), None)
        if witness is None:
            witness = len(kept)
            kept.append((f, mask))
            for v in f:
                by_vertex.setdefault(v, []).append(witness)
        redirect[i] = witness
    return [f for f, _ in kept], redirect


def famify(toks, compress=False):
    out=[]; fam=[]; idx={}; refs=[]; i=0
    while i<len(toks):
        x=toks[i]; i+=1; out.append(x)
        if x==0: out.append(toks[i]); i+=1
        elif x in(1,2): q=toks[i]; out+=toks[i:i+1+q]; i+=1+q
        elif x==3: m=toks[i]; out+=toks[i:i+1+2*m]; i+=1+2*m
        elif x==4: m=toks[i+3]; out+=toks[i:i+4+2*m]; i+=4+2*m
        elif x==7:
            q=toks[i]; i+=1; js=[]
            for _ in range(q):
                m=toks[i]; c=tuple(sorted(set(toks[i+1:i+1+m]))); i+=1+m
                if c not in idx: idx[c]=len(fam); fam.append(c)
                js.append(idx[c])
            refs.append((len(out), q))
            out+=[q]+js
    if compress:
        fam, redirect = maximal_families(fam)
        # The compressed table is only a proposal. Lean checks all remaining
        # independent families and all live candidate covers from scratch.
        compact, pos = [], 0
        for j, q in refs:
            compact.extend(out[pos:j])
            image = list(dict.fromkeys(redirect[k] for k in out[j+1:j+1+q]))
            compact.append(len(image))
            compact.extend(image)
            pos = j+1+q
        compact.extend(out[pos:])
        out = compact
    return out, fam

def split(d, V):
    toks = d['toks']; pos = [0]
    subs = []; pieces = []
    def rd():
        t = toks[pos[0]]; pos[0] += 1; return t
    def rec(P, C, root=False):
        st = (tuple(P), C)
        t = rd()
        if t == 0:
            v = rd()
            assert (C >> v) & 1
            b,adj = V[v]
            a, na = rec([b]+P, C & adj)
            c, nc = rec(P, C & ~(1 << v))
            out = [0, v] + a + c; nodes = 1 + na + nc
        elif t in (1, 2):
            q = rd(); out = [t, q] + [rd() for _ in range(q)]; nodes = 1
        elif t == 3:
            m = rd(); out = [3, m] + [rd() for _ in range(2*m)]; nodes = 1
        elif t == 4:
            out = [4] + [rd() for _ in range(3)]; m = rd(); out += [m] + [rd() for _ in range(2*m)]; nodes = 1
        elif t == 6:
            out = [6]; nodes = 1
        elif t == 7:
            q = rd(); out = [7, q] + [rd() for _ in range(q)]
            nodes = 1
        else:
            raise Exception('bad token %d at %d' % (t, pos[0]))
        if not root and nodes > CH:
            subs.append(st); pieces.append(out)
            return [5, len(subs)-1], 1
        return out, nodes
    root, _ = rec([], (1 << len(V)) - 1, root=True)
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

def braun(ix):
    # index 0 at the root; odd indices to the left, even ones to the right
    if not ix: return '.nil'
    return f'(.node {braun(ix[1::2])} v{ix[0]} {braun(ix[2::2])})'

def blk(b): return '⟨' + ','.join(map(str, b)) + '⟩'

def family_literal(value):
    """Use a balanced exact Nat expression for masks too large for numeral parsing."""
    if value.bit_length() <= 1_000_000:
        return str(value)

    def pack(digits):
        if len(digits) <= 2048:
            return "0x" + digits
        lo = len(digits) // 2
        return f"(Nat.shiftLeft {pack(digits[:-lo])} {4*lo} + {pack(digits[-lo:])})"

    return pack(format(value, "x"))


def main(path, outroot):
    d = json.load(open(path))
    V = vertices(d)
    d['toks'], fam = famify(d['toks'], os.getenv('F3_FAMILY_SHADOW') == '1')
    subs, pieces, root = split(d, V)
    W = len(V); A = sum(a << (i*W) for i,(b,a) in enumerate(V)); F = sum(sum(1<<i for i in c) << (j*W) for j,c in enumerate(fam))
    name = 'P' + os.path.basename(path)[2:-5]
    os.makedirs(f'{outroot}/{name}', exist_ok=True)
    s = 'true' if d['s'] else 'false'
    keys = ','.join(f'({i},{u})' for i,u in d['keys'])
    G = int(os.environ.get('G', '8'))
    rows_per_file = int(os.environ.get('TABLE_ROWS', '24'))
    if rows_per_file < 0:
        raise ValueError('TABLE_ROWS must be nonnegative')
    header = f'set_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
    table_defs = [
        f'def p : Prof := ⟨{d["n"]},{d["L"]},{d["H"]},{s}⟩',
        f'def keys : List (Nat × Nat) := [{keys}]',
        '\n'.join(f'def v{w} : Vtx := ⟨{blk(b)},{a}⟩' for w,(b,a) in enumerate(V)),
        'def vs : List Vtx := [' + ','.join(f'v{w}' for w in range(len(V))) + ']',
        'def vt : VT := ' + braun(list(range(len(V)))),
        f'def W : Nat := {W}', f'def A : Nat := {A}']
    fam_defs = [
        f'def F : Nat := {family_literal(F)}', f'def nf : Nat := {len(fam)}',
        'def fams : List (List Nat) := [' + ','.join('[' + ','.join(map(str,c)) + ']' for c in fam) + ']']
    table_files = []
    if rows_per_file > 0 and len(V) > rows_per_file:
        open(f'{outroot}/{name}/TableData.lean','w').write(
            '\n'.join([f'import TreeDefs\n{header}'] + table_defs + [f'end {name}\n']))
        table_files.append('TableData')
        starts = list(range(0, len(V), rows_per_file))
        base = [f'import {name}.TableData']
        for r, st in enumerate(starts):
            fn = f'TableRows{r}'
            ln = min(rows_per_file, len(V) - st)
            table_files.append(fn)
            base.append(f'import {name}.{fn}')
            open(f'{outroot}/{name}/{fn}.lean','w').write(
                f'import {name}.TableData\n{header}'
                f'theorem tableRows{r} : tablePrefixOK {st} {ln} (vs.drop {st}) = true := by decide +kernel\n'
                f'theorem adjsRows{r} : adjsPrefixOK A W {st} {ln} (vs.drop {st}) = true := by decide +kernel\n'
                f'end {name}\n')
        base += [header] + fam_defs
        base += [
            'theorem aok : adjsOK A W 0 vs = true := by',
            f'  have suffix{len(starts)} : adjsOK A W {len(V)} (vs.drop {len(V)}) = true := by decide +kernel']
        for r, st in reversed(list(enumerate(starts))):
            ln = min(rows_per_file, len(V) - st)
            base += [
                f'  have suffix{r} : adjsOK A W {st} (vs.drop {st}) = true := by',
                f'    refine adjsOK_of_prefix_drop A W {st} {ln} _ adjsRows{r} ?_',
                f'    rw [List.drop_drop]',
                f'    exact suffix{r+1}']
        base += [
            '  exact suffix0',
            'theorem fok : famsOK A W F nf fams = true := by decide +kernel',
            'theorem vok : vtxsOK p keys vs vt = true := by',
            '  refine vtxsOK_of_parts (by decide +kernel) ?_ (by decide +kernel)',
            f'  have suffix{len(starts)} : tableOK {len(V)} (vs.drop {len(V)}) = true := by decide +kernel']
        for r, st in reversed(list(enumerate(starts))):
            ln = min(rows_per_file, len(V) - st)
            base += [
                f'  have suffix{r} : tableOK {st} (vs.drop {st}) = true := by',
                f'    refine tableOK_of_prefix_drop {st} {ln} _ tableRows{r} ?_',
                f'    rw [List.drop_drop]',
                f'    exact suffix{r+1}']
        base += ['  exact suffix0', f'end {name}\n']
    else:
        base = [f'import TreeDefs\n{header}'] + table_defs + fam_defs + [
            'theorem aok : adjsOK A W 0 vs = true := by decide +kernel',
            'theorem fok : famsOK A W F nf fams = true := by decide +kernel',
            'theorem vok : vtxsOK p keys vs vt = true := by decide +kernel',
            f'end {name}\n']
    open(f'{outroot}/{name}/Base.lean','w').write('\n'.join(base))
    open(f'{outroot}/{name}/Subs.lean','w').write(
        f'import {name}.Base\nset_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
        'def subs : List St := [' + ',\n  '.join(f'⟨[{",".join(blk(b) for b in P)}],{C}⟩' for P,C in subs) + ']\n'
        f'theorem subs_len : subs.length = {len(subs)} := by decide +kernel\nend {name}\n')
    files = []
    for g0 in range(0, len(pieces), G):
        fn = f'Q{g0//G}'; files.append(fn)
        body = [f'import {name}.Subs\nset_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n']
        for j in range(g0, min(g0+G, len(pieces))):
            body.append(f'def d{j} : {chunks(pieces[j])}\n'
                f'theorem ok{j} : pieceOK p vs vt A W F nf subs {j} d{j} = true := by decide +kernel\n')
        body.append(f'end {name}\n')
        open(f'{outroot}/{name}/{fn}.lean','w').write('\n'.join(body))
    open(f'{outroot}/{name}/Root.lean','w').write(
        f'import {name}.Subs\nset_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
        f'def dr : {chunks(root)}\n'
        f'theorem okr : rootOK p vs vt A W F nf subs dr = true := by decide +kernel\nend {name}\n')
    imps = ''.join(f'import {name}.{fn}\n' for fn in files)
    cases = ''.join(f'    | {j}, _ => ⟨d{j}, ok{j}⟩\n' for j in range(len(pieces)))
    open(f'{outroot}/{name}/All.lean','w').write(
        f'import TreeSound\nimport {name}.Root\n{imps}set_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n'
        f'theorem pieces : ∀ j < subs.length, ∃ d, pieceOK p vs vt A W F nf subs j d = true := by\n'
        f'  rw [subs_len]\n  exact fun j hj => match j, hj with\n{cases}'
        f'    | _ + {len(pieces)}, h => absurd h (by omega)\n'
        f'theorem closed {{x : ℕ → ℤ}} {{S : Finset PacketSixteen.Block}}\n'
        f'    (model : PacketSixteen.Model x p.n p.L p.H p.s S)\n'
        f'    (search : PacketSixteen.Search p.n p.L p.H p.s p.T S) : False :=\n'
        f'  profile_sound (by decide) vok aok fok pieces okr model search\nend {name}\n'
        f'#print axioms {name}.closed\n')
    # modules in dependency order; Q files and Root are independent of each other
    with open(f'{outroot}/{name}/modules.txt','w') as mf:
        mf.write('\n'.join([f'{name}/{fn}' for fn in table_files] + [f'{name}/Base', f'{name}/Subs'] + [f'{name}/{fn}' for fn in files] + [f'{name}/Root', f'{name}/All']) + '\n')
    print(name, len(V), len(pieces), len(files), len(root))

if __name__ == '__main__':
    for f in sys.argv[2:]: main(f, sys.argv[1])
