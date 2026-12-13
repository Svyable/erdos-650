import re,sys
from pathlib import Path
expected=set("strict_contains_step packed_steps packed_high_steps_impossible edgeCheck_iff edge_step_lt descends_step_lt walkCheck_sound cycle_impossible three_cycle_checked reverse_edges_absent three_cycle_impossible".split())
prefix="Erdos650.GapWord."
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
records=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(sys.argv[1]).read_text())
require(len(records)==len(expected) and {n for n,_ in records}=={prefix+n for n in expected},"audit names")
for n,a in records:
    require({v.strip() for v in a.split(",") if v.strip()}<={"propext","Classical.choice","Quot.sound"},n)
src=Path(sys.argv[2]).read_text()
src=re.sub(r"/-[\s\S]*?-/|--[^\n]*","",src)
require(not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b",src,re.M),"proof escape")
print("PASS: 11 named standard-axiom audits")
