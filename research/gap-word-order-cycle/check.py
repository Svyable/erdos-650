"""Independent order-word replay. No solver or floating arithmetic."""
from itertools import combinations, product
import json

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def slots(row):
    return set(zip(row, row[1:]))

def dominates(a, b):
    return any(l <= u and v <= r and (l < u or v < r)
               for l, r in a for u, v in b)

def graph(rows):
    edges = [slots(r) for r in rows]
    return {(i,j) for i,j in product(range(len(rows)), repeat=2)
            if i != j and dominates(edges[i], edges[j])}

def main():
    witness = [(0,1,4),(1,3,6),(0,2,5,6)]
    require(graph(witness) == {(0,1),(1,2),(2,0)}, "three-cycle witness")
    require(all(not slots(a)&slots(b) for a,b in combinations(witness,2)),
            "no common gap slot")
    rows = [r for k in (3,4) for r in combinations(range(7), k)]
    ss = list(map(slots,rows))
    D = {(i,j):dominates(ss[i],ss[j]) for i,j in product(range(len(rows)),repeat=2)}
    surviving = 0
    cycles = []
    for i,j,k in combinations(range(len(rows)),3):
        pairs = ((i,j),(i,k),(j,k))
        if any(ss[a]&ss[b] or (D[a,b] and D[b,a]) for a,b in pairs):
            continue
        surviving += 1
        if (D[i,j] and D[j,k] and D[k,i]) or (D[i,k] and D[k,j] and D[j,i]):
            cycles.append([rows[i],rows[j],rows[k]])
    require(surviving == 5156 and len(cycles) == 4, "finite order-type census")
    require(graph([(0,2,4),(0,1,2)]) == {(0,1)}, "acyclic realizable control")
    # Independent arithmetic check of packing and containment on 7 positions.
    intervals = list(combinations(range(7),2))
    checked = 0
    for gaps in product((1,2,3), repeat=6):
        coord = [0]
        for g in gaps:
            coord.append(coord[-1]+g)
        for l,r in intervals:
            for u,v in intervals:
                if l <= u < v <= r and (l,r)!=(u,v):
                    require(coord[r]-coord[l] > coord[v]-coord[u], "strict containment")
                    checked += 1
    return dict(status="PASS", row_types=len(rows),
                pairwise_clean_triples=surviving, longer_cycles=len(cycles),
                witnesses=cycles, arithmetic_checks=checked,
                scope="order-only necessary filter; not a Hall theorem")
if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True))
