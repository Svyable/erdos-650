import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
empty = re.findall(r"'([^']+)' does not depend on any axioms", text)
names = {n for n, _ in rows} | set(empty)
expected = {f"DivisibilityCut.{n}" for n in
            ("sub_progression", "middle_index", "back_index", "crt_cut", "spacing")}
if names != expected or len(rows) + len(empty) != len(expected):
    raise SystemExit(f"Missing, duplicate, or unexpected audit declarations: {names}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in rows:
    used = {p.strip() for p in raw.split(",") if p.strip()}
    if not used <= allowed:
        raise SystemExit(f"Forbidden axiom for {name}: {used - allowed}")
print(f"PASS: {len(expected)} axiom audits; standard allowlist only")
