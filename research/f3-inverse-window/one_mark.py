"""Complete one-new-mark search for minimal Hall obstructions.
A new mark has >=2 owners; at least one label is < N. Thus it
belongs to a consecutive triple with two retained marks. The three
possible completions use actual integer divisibility. No coordinate bound.
"""
from inverse_window import LEMM_X,LEMM,TIGHT_X,TIGHT,best_cover,require
from itertools import combinations
from concurrent.futures import ProcessPoolExecutor

def candidates(X,G):
    C=set()
    for u,v in combinations(sorted(G),2):
        a=v-u
        if (X+u)%a==0:C.update([u-a,v+a])
        if a%2==0 and (X+u)%(a//2)==0:C.add(u+a//2)
    return {z for z in C-set(G) if X+z>1}

def task(t):
    name,X,pool,g=t
    tested=0;old_sets=0;bad=0;best=0;events=0;record=None;seen=set()
    for H in combinations(pool,g-1):
        old_sets+=1
        for z in candidates(X,H):
            G=tuple(sorted(H+(z,)))
            if G in seen:continue
            seen.add(G);tested+=1
            b,_,e=best_cover(X,G);events+=e
            if b[0]>best:best=b[0];record=(G,b)
            if b[0]>g:
                bad+=1
                print('FOUND',name,g,G,b,flush=True)
    return dict(pool=name,marks=g,old_sets=old_sets,mutated_sets=tested,max_labels=best,bad=bad,events=events,record=record)

if __name__=='__main__':
    tasks=[(name,X,pool,g) for name,X,pool in [('Lemm',LEMM_X,LEMM),('Tight15',TIGHT_X,TIGHT)] for g in (13,14,15)]
    with ProcessPoolExecutor(max_workers=5) as ex:results=list(ex.map(task,tasks))
    for res in results:print(res)
    require([r['mutated_sets'] for r in results]==[71642,25888,6436,11578,3116,513],'mutation counts')
    require([r['max_labels'] for r in results]==[12,13,15,12,13,15],'max label counts')
    require(all(r['bad']==0 for r in results),'smaller obstruction')
    require(sum(r['events'] for r in results)==4568304,'event count')
    print('COMPLETE_ONE_MARK_SEARCH_PASS',sum(r['mutated_sets'] for r in results))
