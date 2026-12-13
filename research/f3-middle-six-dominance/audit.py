import re,sys
from pathlib import Path
p=Path("../research/f3-middle-six-dominance/Dominance.lean")
if re.search(r"\b(sorry|admit|native_decide|axiom)\b", p.read_text()):
    raise SystemExit("Forbidden proof token")
prefix="Erdos650Twelve.MiddleSixRank."
expected={prefix+x for x in ["advance_sound","row_bounds",*[f"check{i}" for i in range(6)],"middle_six_geometry_impossible","middle_six_window_impossible"]}
allowed={"propext","Classical.choice","Quot.sound"}
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.strip(): continue
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    n=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
    if m:
        name=m[1]; axioms=set(x.strip() for x in m[2].split(",") if x.strip())
    elif n: name=n[1]; axioms=set()
    else: raise SystemExit("Unexpected output: "+line)
    if axioms-allowed: raise SystemExit(f"{name}: {axioms-allowed}")
    seen.add(name)
if seen!=expected: raise SystemExit(f"Audit mismatch: {expected-seen}, {seen-expected}")
print("PASS: 10 exact declarations; standard axioms only")
