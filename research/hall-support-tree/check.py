"""Exhaustive small abstract graphs and concrete false-strengthening controls."""
from itertools import combinations, permutations
from collections import deque

def require(ok,msg):
    if not ok:raise RuntimeError(msg)

def strict(rows,marks,E):
    return len(rows)==len(marks)+1 and all(
        len(set().union(*(E[b] for b in U)))>=len(U)+1
        for i in range(1,len(marks)+1) for U in combinations(marks,i))

def rooted(rows,marks,E,root):
    for values in permutations([a for a in rows if a!=root],len(marks)):
        child=dict(zip(marks,values))
        if not all(child[b] in E[b] for b in marks):continue
        rank={root:0}; parent={}; q=deque([root])
        while q:
            a=q.popleft()
            for b in marks:
                z=child[b]
                if a in E[b] and z not in rank:
                    rank[z]=rank[a]+1;parent[b]=a;q.append(z)
        if len(rank)==len(rows):
            require(len(set(child.values()))==len(marks),'unique children')
            require(all(parent[b] in E[b] and rank[parent[b]]<rank[child[b]] for b in marks),'actual descent')
            return True
    return False

def main():
    count=checks=valid=0
    for n in range(1,5):
        rows=tuple(range(n));marks=tuple(range(n-1))
        edges=[(a,b) for a in rows for b in marks]
        for mask in range(1<<len(edges)):
            E={b:set() for b in marks}
            for i,(a,b) in enumerate(edges):
                if mask>>i&1:E[b].add(a)
            s=strict(rows,marks,E);valid+=s;count+=1
            for root in rows:
                require(rooted(rows,marks,E,root)==s,'tree iff strict')
                checks+=1
    # Every mark degree two is insufficient: two marks share the same two rows.
    rows=(0,1,2,3);marks=(0,1,2);E={0:{0,1},1:{0,1},2:{2,3}}
    require(all(len(v)==2 for v in E.values()) and not strict(rows,marks,E),'degree-only falsifier')
    require(not rooted(rows,marks,E,0),'unreachable component')
    # Star: a strict circuit may require one row to parent three marks.
    E={0:{0,1},1:{0,2},2:{0,3}}
    require(strict(rows,marks,E) and all(rooted(rows,marks,E,a) for a in rows),'star')
    require(sum(0 in v for v in E.values())==3,'degree-two tree false')
    print('PASS',count,'graphs;',checks,'root tests;',valid,'strict circuits; degree-only and star controls')
if __name__=='__main__':main()
