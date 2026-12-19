"""Exercise the Q partition/join without needing Lean or hosted runners."""
from pathlib import Path

def check(ok):
    if not ok:
        raise AssertionError("control failed")
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
src = (here / "donor-fanout.py").read_text()
subprocess.run(["bash", "-n", str(here / "donor-fanout.sh")], check=True)

ns={"__name__":"exercise"}; exec(src,ns)
d="P15_4_11_0"
qs = [f"Q{i}" for i in range(5120)]
groups = ns["groups"](qs)
check(len(groups) == 72)
check(sum(map(len, groups)) == 5120)
check(all(len(g) in (71, 72) for g in groups))
check(sorted(sum(groups, [])) == sorted(qs))
for batch in range(72):
    check(groups[batch] == qs[batch::72])
mods=[f"{d}/{x}" for x in ("TableData","TableRows0","Base","Subs","Root","All")] + [f"{d}/Q{i}" for i in range(25)]
def fail(fn):
    try: fn()
    except (ValueError, FileNotFoundError): return
    raise AssertionError("mutation accepted")
fail(lambda: ns["modules"](mods+[mods[-1]],d))
fail(lambda: ns["modules"]([x for x in mods if not x.endswith("/All")],d))
with tempfile.TemporaryDirectory() as t:
    import json
    p=Path(t)
    w=p/"work"; (w/d).mkdir(parents=True)
    r=p/"raw"; r.write_text("example")
    (w/d/"modules.txt").write_text("\n".join(mods)+"\n")
    for m in [*mods]:
        (w/f"{m}.lean").write_text(f"import {d}.Subs\n")
    all_imp = [f"import {d}.Q{i}\n" for i in range(25)]
    (w/d/"All.lean").write_text(f"import TreeSound\nimport {d}.Root\n"+"".join(all_imp))
    def cmd(mode,*extra):
        sys.argv=["donor-fanout.py",mode,str(w),d,str(r),*extra]
        ns["main"]()
    cmd("plan")
    cmd("verify")
    r.write_text("changed"); fail(lambda: cmd("verify")); r.write_text("example")
    a=w/d/"All.lean"; original=a.read_text(); a.write_text(original.replace(all_imp[24],""))
    fail(lambda: cmd("verify"));fail(lambda: ns["plan"](w,d,r)); a.write_text(original)
    b=p/"batches"; b.mkdir()
    for i, batch in enumerate(ns["groups"]([f"{d}/Q{i}" for i in range(25)])):
        for x in batch:
            for ext in ("olean","log"):
                (w/f"{x}.{ext}").write_text(f"sample {x}.{ext}")
        cmd("pack","--shards",str(b/f"q-batch-{i}"),"--batch",str(i))
        for x in batch:
            for ext in ("olean","log"): (w/f"{x}.{ext}").unlink()
    cmd("verify-piece","--shards",str(b/"q-batch-0"),"--batch","0")
    fail(lambda: cmd("verify-piece","--shards",str(b/"q-batch-0"),"--batch","12"))
    f=b/"q-batch-0"/d/"Q0.olean"; tmp=f.read_text();f.unlink()
    fail(lambda: cmd("join","--shards",str(b))); check(not list((w/d).glob("*.olean")))
    f.write_text(tmp+"changed")
    fail(lambda: cmd("verify-piece","--shards",str(b/"q-batch-0"),"--batch","0"))
    fail(lambda: cmd("join","--shards",str(b)))
    f.write_text(tmp)
    rec=b/"q-batch-11"/"receipt.json"; rr=rec.read_text()
    v=json.loads(rr);v["plan"]="0"*64;rec.write_text(json.dumps(v))
    fail(lambda: cmd("join","--shards",str(b))); rec.write_text(rr)
    cmd("join","--shards",str(b))
    check(len(list((w/d).glob("Q*.olean"))) == 25)
print("PASS: independent complete partition, changed raw/input, dropped import, missing/altered shard, wrong checkpoint/index/plan, successful join")
