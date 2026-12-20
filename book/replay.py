"""Compile only from preserved Lean sources or this run's prerequisites."""
from pathlib import Path as P
import sys,re,os,subprocess as sp,hashlib
mode=sys.argv[1]; name=os.environ.get('DONOR','')
def run(*args):sp.run(args,check=True)
def visit(m):
 if m in seen:return
 seen.add(m)
 if P(m+'.olean').exists():return
 p=P(m+'.lean');s=p.read_text()
 if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|constant)\s',s,re.M):raise ValueError(m)
 deps=[]
 for v in re.findall(r'^(?:public )?import ([\w.]+)',s,re.M):
  if v.split('.')[0] in ('Mathlib','Std','Init'):continue
  v=v.replace('.','/'); visit(v);deps.append(v+'.olean')
 if not re.fullmatch('[A-Za-z0-9_/]+',m):raise ValueError(m)
 lines.append(m+'.olean: '+' '.join(deps)+'\n\t@lean -DwarningAsError=true -o $@ '+m+'.lean >'+m+'.log 2>&1 || { cat '+m+'.log; exit 1; }')
seen=set();lines=[]
if mode=='base': roots=['TreeSound','FamilyShards','RankedRung','PacketMirror']
elif mode=='lower': roots=['Closure']
elif mode=='prepare': roots=[name+'/Root']
elif mode=='piece':
 i,n=map(int,sys.argv[2:]); roots=[str(p.with_suffix('')) for p in P(name).glob('Q*.lean') if int(p.stem[1:])%n==i]
elif mode=='whole':roots=[name+'/All']
elif mode=='join':
 roots=[str(p.with_suffix('')) for p in P('.').glob('P15_*/All.lean')]
 if len(roots)!=26:raise ValueError(len(roots))
 for p in P('.').glob('P15_*/Q*.lean'):
  if not p.with_suffix('.olean').is_file():raise ValueError(p)
else:raise ValueError(mode)
if not roots:raise ValueError('empty')
for m in roots:visit(m)
print(mode,name,len(lines),flush=True)
P('Replay.mk').write_text('all: '+' '.join(m+'.olean' for m in roots)+'\n'+'\n'.join(lines)+'\n')
if os.getenv('DRY'):sys.exit(0)
run('make','-j3','-f','Replay.mk','all')
if mode=='piece':
 with open('../pieces','w') as f:
  for m in roots:
   for p in sorted(P(name).glob(P(m).name+'.olean*')):print(p,file=f)
