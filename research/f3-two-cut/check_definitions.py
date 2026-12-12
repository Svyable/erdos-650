"""Fail if the independent project changes the existing Good/f3 statement."""
from pathlib import Path

here = Path(__file__).resolve().parent
source = here.parent / "f3-triangles" / "F3Nine.lean"
text = source.read_text()
start = text.index("def Good (m r : ℕ) : Prop :=")
end = text.index("\n", text.index("noncomputable def f3 (m : ℕ) : ℕ :=", start))
expected = text[start:end]
actual = (here / "PinnedDefinitions.lean").read_text()
if expected not in actual:
    raise SystemExit("Pinned Good/f3 definitions differ from repository statement")
print("Exact repository Good/f3 definitions preserved")
