from smtcheck import *
st=Counter()
X=10560216278952803440879138996347219778358565593624
A=[1361,1376,1451,1466,1481,1496,1556,1571,1586,1601,1616,1676,1691,1706,1721,1796,1811]
for opts in [set(),{'coupled'},{'coupled','anchor','top','flags'},{'dual','allspan','anchor'}]:
    st=Counter(); check(1811,X,A,opts,st,full=True); print(sorted(opts),dict(st))
