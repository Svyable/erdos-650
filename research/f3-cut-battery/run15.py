import subprocess,sys,concurrent.futures as cf
tag=sys.argv[1]; cap=sys.argv[2]; flags=sys.argv[3:]
profs=[l.split() for l in open('results/profiles15.txt')]
def run(p):
    out=subprocess.run(['./cut_tree','--15','--outer','--signs','--profile',*p,'--cap',cap,'--survive','--leafspan',*flags],capture_output=True,text=True).stdout
    lines=[l for l in out.splitlines() if l.startswith('15 ')]
    surv=[l for l in out.splitlines() if l.startswith('SURV')]
    return ' '.join(p), (lines[-1] if lines else 'NOLINE '+' '.join(p)), surv
with cf.ThreadPoolExecutor(4) as ex, open(f'results/{tag}.txt','w') as f, open(f'results/{tag}.surv','w') as g:
    for p,l,s in ex.map(run,profs):
        f.write(l+'\n'); f.flush()
        for x in s: g.write(x+'\n')
