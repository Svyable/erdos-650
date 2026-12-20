#!/usr/bin/env python3
"""usage: audit.py DIR NAME...  Every NAME must appear in a `#print axioms`
log under DIR, and every audited declaration may use only the standard axioms."""
import pathlib, re, sys
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
root, want = pathlib.Path(sys.argv[1]), set(sys.argv[2:])
seen = set()
for log in root.rglob('*.log'):
    s = log.read_text()
    if 'sorryAx' in s: sys.exit(f'sorryAx in {log}')
    for name, ax in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s):
        bad = {a.strip() for a in ax.split(',') if a.strip()} - allowed
        if bad: sys.exit(f'unexpected axioms {name} {bad}')
        seen.add(name)
missing = want - seen
if missing: sys.exit(f'missing axiom audits {sorted(missing)}')
print('AXIOM_AUDIT_PASS', len(want), 'required,', len(seen), 'audited, standard axioms only')
