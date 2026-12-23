import re
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
empty = re.findall(r"'([^']+)' does not depend on any axioms", text)
names = {name for name, _ in rows} | set(empty)
expected = {
    "Erdos650Compact.hits_add_period",
    "Erdos650Compact.hits_add_mul_period",
    "Erdos650Compact.hits_iff_mod",
    "Erdos650Compact.forall_hits_iff_forall_lt",
    "Erdos650Compact.forall_hits_two_mul_iff",
    "Erdos650Compact.forall_hits_three_mul_iff",
    "Erdos650Compact.control_positive",
    "Erdos650Compact.control_falsifier",
    "Erdos650Compact.control_boundary",
}
if names != expected or len(rows) + len(empty) != len(expected):
    raise SystemExit(f"Missing, duplicate, or unexpected audit declarations: {names}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in rows:
    used = {part.strip() for part in raw.split(",") if part.strip()}
    if not used <= allowed:
        raise SystemExit(f"Forbidden transitive axiom for {name}: {used - allowed}")
print(f"PASS: {len(expected)} named transitive axiom audits; standard allowlist only")
