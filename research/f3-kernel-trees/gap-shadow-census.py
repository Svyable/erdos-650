"""Exact diagnostic for raw gap certificates: not a Lean coverage proof."""
import collections, gzip, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path.cwd()))
from split import vertices

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def scan(path):
    d=json.load(gzip.open(path,'rt') if str(path).endswith('.gz') else open(path))
    n,L,H,s=(d[k] for k in ['n','L','H','s'])
    V=[b for b,_ in vertices(d)]
    it=iter(d['toks'])
    def row(r,P):
        if r==6 and s: return [(L-1,1),(n,-1)]
        if r==7 and s: return [(H-1,1),(n,-2)]
        if r<64: raise ValueError(('non-equality frame row',r))
        i,u,t,ss,v,j=V[P[(r-64)//16]]
        k=(r-64)%16
        rows={2:[(t,1),(u,-2),(i,1)],3:[(v,1),(ss,-1),(u,-1),(i,1)],4:[(j,1),(v,-1),(u,-1),(i,1)]}
        return rows[k]
    def canon(cs):
        c=collections.Counter()
        for r,a in cs: c[r]+=a
        return tuple(sorted((r,a) for r,a in c.items() if a))
    counts=collections.Counter(); shapes=collections.Counter()
    stack=[()]
    while stack:
        P=stack.pop(); tag=next(it)
        if tag==0:
            v=next(it); stack.extend((P,(v,)+P))
        elif tag in (1,2): 
            for _ in range(next(it)): next(it)
        elif tag==3:
            for _ in range(2*next(it)): next(it)
        elif tag==4:
            p,q,den,m=(next(it) for _ in range(4))
            target=(V[P[p]][:2], V[P[q]][:2])
            (i,u),(k,w)=target
            require((i,u)!=(k,w) and den>0, ("invalid target", path, target, den))
            parts=[]
            for _ in range(m):
                ident,z=next(it),next(it)
                coef=(z//2 if z%2==0 else -(z+1)//2)
                parts.append(canon((r,coef*a) for r,a in row(ident,P)))
            delta=canon(((u,-den),(i,den),(w,den),(k,-den)))
            require(not canon([x for part in [*parts,delta] for x in part]), ("unbalanced gap identity", path, target))
            marks=sorted({r for part in [*parts,delta] for r,_ in part if r!=n}|{i,u,k,w})
            rmap={r:k for k,r in enumerate(marks)}; rmap[n]=-1
            enc=lambda part: tuple(sorted((rmap[r],a) for r,a in part))
            sh=(tuple(sorted(map(enc,parts))),enc(delta),rmap[i],rmap[u],rmap[k],rmap[w])
            inv=tuple(sorted(map(enc,[tuple((r,-a) for r,a in part) for part in parts]))),enc(tuple((r,-a) for r,a in delta)),rmap[k],rmap[w],rmap[i],rmap[u]
            shapes[min(sh,inv)]+=1; counts[len(marks)]+=1
        elif tag==7:
            for _ in range(next(it)):
                for _ in range(next(it)): next(it)
        elif tag!=6: raise ValueError(tag)
    require(next(it,None) is None, ("trailing tokens", path))
    return counts,shapes

profiles=collections.defaultdict(set)
for name in sys.argv[1:]:
    c,s=scan(pathlib.Path(name));print(pathlib.Path(name).name, 'exact gap leaves',sum(c.values()),'support histogram',dict(sorted(c.items())),'distinct shadows',len(s),flush=True)
    for key in s: profiles[key].add(pathlib.Path(name).name)
shared=[files for files in profiles.values() if len(files)>1]
print('shared shapes',len(shared),'max profiles per shape',max(map(len,shared), default=0))

if shared:
    best = min(((-len(files), key) for key, files in profiles.items() if len(files) > 1))[1]
    smallest = min((len({r for row in [*key[0],key[1]] for r,_ in row if r>=0}|set(key[2:])), key) for key, files in profiles.items() if len(files)>1)
    print('most widely shared:', best, sorted(profiles[best]))
    print('smallest shared support:', smallest, sorted(profiles[smallest[1]]))
