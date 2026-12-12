#!/usr/bin/env python3
"""Byte-check Challenge/Solution definition + theorem statements against
formal-conjectures 650.lean. Usage:
  curl -sL https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/650.lean -o /tmp/650.lean
  python3 scripts/check-statements.py /tmp/650.lean
Exits nonzero on any mismatch. Positive control: the fc file itself must
contain all three statements. Negative control: a mutated statement must
be rejected (checked inline)."""
import pathlib, re, sys
fc = pathlib.Path(sys.argv[1]).read_text()
root = pathlib.Path(__file__).resolve().parent.parent
defblock = r'noncomputable def f \(m : ℕ\) : ℕ :=\n  sSup \{r : ℕ \|.*?\}\n'
thms = [r'theorem erdos_650\.parts\.i \(m : ℕ\) : f m = min m ⌈2 \* Real\.sqrt m⌉₊',
        r'theorem erdos_650\.parts\.ii : ¬ ∀ m : ℕ, \(f m : ℝ\) ≤ Real\.sqrt m',
        r'theorem erdos_650\.variants\.erdos_selfridge \(m : ℕ\) : f \(m \^ 2\) ≤ 2 \* m']
m = re.search(defblock, fc, re.S)
assert m, "fc def not found (positive control failed)"
for thm in thms:
    assert re.search(thm, fc), f"fc statement not found: {thm}"
# negative control: mutation must not match
assert not re.search(thms[2].replace('2 \\* m', '3 \\* m'), fc)
ok = True
for name in ['Challenge.lean', 'Solution.lean']:
    t = (root / name).read_text()
    m2 = re.search(defblock, t, re.S)
    same = bool(m2) and m.group(0) == m2.group(0)
    print(name, "def byte-identical:", same); ok &= same
    for thm in thms:
        hit = bool(re.search(thm, t)); print(" ", thm[:44], hit); ok &= hit
sys.exit(0 if ok else 1)
