import sys,re,time
from pathlib import Path
R=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(R/'f3-book-dichotomy'))
sys.path.insert(0,str(R/'f3-first-failure'))
import dichotomy as D, strengthen as S
from full_menu import run
def go(prof,regime,to,mode='base'):
    s=D.build(prof,mode,'all',to)
    ps=re.findall(r'\(declare-const p(\d+)_(\d+) Bool\)',s)
    gap=lambda i,j:f'(- z{j} z{i})'
    L=[f'(assert (=> p{i}_{j} (>= {gap(i,j)} (/ 3 10))))' for i,j in ps]   # SHORT-STEP hypothesis
    if regime=='anchor':
        L.append('(assert '+S.OR([f'(and p{i}_{j} (<= {gap(i,j)} (/ 1 3)))' for i,j in ps])+')')
    elif regime=='noanchor':
        L+= [f'(assert (=> p{i}_{j} (> {gap(i,j)} (/ 1 3))))' for i,j in ps]
    s=S.extend(s,L); t=time.monotonic(); a=run(s).strip()
    print(prof,mode,regime,a,f'{time.monotonic()-t:.1f}s',flush=True)
if __name__=='__main__':
    a=sys.argv[1:]; go(tuple(map(int,a[0:5])),a[5],int(a[6]),a[7] if len(a)>7 else 'base')
