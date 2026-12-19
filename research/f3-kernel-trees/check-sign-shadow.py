"""Check exact opposite-shadow cuts, including invalid shortcuts."""
import ast
from math import lcm
from fractions import Fraction
from pathlib import Path
src=Path(__file__).with_name('gen.py').read_text()
names={'add','exact_eliminator','check_farkas','signcert_project'}
ns=dict(lcm=lcm,Fraction=Fraction,NV=3)
exec(compile(ast.Module(body=[x for x in ast.parse(src).body if isinstance(x,ast.FunctionDef) and x.name in names],type_ignores=[]),'gen.py','exec'),ns)
eq=lambda r,c=0:('E',r,c,True)
ge=lambda r,c:('I',r,c,False)
rows=[eq({0:1,1:-1}),ge({0:2},1),ge({1:-3},1)]
cases=[
(rows,True),
([rows[0],rows[0],rows[1],rows[2]],True),
([rows[0],ge({0:3,1:-3},1)],True),
([rows[0],ge({0:3,1:-3},0)],False),
([rows[0],ge({0:2},0),ge({1:-3},0)],False),
([rows[0],ge({0:2},1),ge({1:3},1)],False),
([rows[0],ge({0:2},1),ge({1:-3,2:1},1)],False),
([eq({0:1,1:-1},1),ge({0:2},1),ge({1:-3},1)],False),
([rows[0],ge({0:2},0),ge({0:7},1),ge({1:-3},0)],True),
]
for rs,expected in cases:
    wit=ns['signcert_project'](rs)
    if (wit is not None)!=expected or (wit is not None and not ns['check_farkas'](rs,wit)):
        raise ValueError((rs,expected,wit))
print(f'{len(cases)} exact sign-shadow controls passed')
