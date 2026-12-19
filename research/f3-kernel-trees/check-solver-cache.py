import ast
import os
from pathlib import Path
import sys
p=Path(sys.argv[1])
names={'fits_primal','check_farkas','global_kind','core_probe','core_store'}
code=ast.parse(p.read_text())
scope={'NV':2,'cores':{}}
exec(compile(ast.Module(body=[n for n in code.body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(p),'exec'),scope)
def need(x):
    if not x: raise AssertionError('exact control failed')
r=[(('B0',0),{0:1},1,False),(('B1',1),{0:-1},0,False)]
store,probe,fit=[scope[n] for n in ('core_store','core_probe','fits_primal')]
need(fit(r[:1],([2,0],2)))
need(not fit(r,([2,0],2)))
need(fit([('eq',{0:2,1:-1},0,True)],([1,2],3)))
need(not fit([('eq',{0:2,1:-1},0,True)],([1,0],3)))
store(r,[5,7],[1,1])
need(probe(r,[5,7])==[1,1])
s=[(('B1',0),{0:-1},0,False),(('B0',1),{0:1},1,False)]
need(probe(s,[7,5])==[1,1])
need(probe(s,[8,5]) is None)
need(probe([(s[0][0],{0:1},0,False),s[1]],[7,5]) is None)
need(probe([s[0],(s[1][0],{0:1},0,False)],[7,5]) is None)
print('9 exact cache controls passed')
