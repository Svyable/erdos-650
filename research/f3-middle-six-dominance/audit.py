import re,sys
from pathlib import Path
p=Path("../research/f3-middle-six-dominance/Dominance.lean")
if re.search(r"\b(sorry|admit|native_decide|axiom)\b", p.read_text()):
    raise SystemExit("Forbidden proof token")
prefix="Erdos650Twelve.MiddleSixRank."
expected={prefix+x for x in ["advance_sound","row_bounds",*[f"check{i}" for i in range(6)],"middle_six_geometry_impossible","middle_six_window_impossible"]}
allowed={"propext","Classical.choice","Quot.sound"}
seen=set()
log=Path(sys.argv[1]).read_text()
pattern=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
for m in re.finditer(pattern,log):
    name=m[1]
    axioms=set(x.strip() for x in (m[2] or "").split(",") if x.strip())
    if axioms-allowed: raise SystemExit(f"{name}: {axioms-allowed}")
    if name in seen: raise SystemExit(f"duplicate {name}")
    seen.add(name)
remaining=re.sub(pattern,"",log).strip()
if remaining: raise SystemExit("Unexpected output: "+remaining)
if seen!=expected: raise SystemExit(f"Audit mismatch: {expected-seen}, {seen-expected}")
print("PASS: 10 exact declarations; standard axioms only")
