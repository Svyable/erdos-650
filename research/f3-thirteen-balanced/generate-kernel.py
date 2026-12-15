"""Generate a fixed partition of the outer search for plain Lean kernel replay."""
import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
ns = "Erdos650Twelve.BalancedRank"
modules = {}
pieces = []
offset = 0
grouped_blocks = {0, 25, 50, 75, 100, 225}

while offset < 295:
    block = (offset // 25) * 25
    width = 5 if block in grouped_blocks else 1
    module = f"RankChunk{block}" if width == 5 else f"Solo{offset}"
    lemma = f"chunk{offset}" if width == 5 else f"solo{offset}"
    modules.setdefault(module, []).append(
        f"theorem {lemma} : searchOuter (((choices 4).drop {offset}).take {width}) = false "
        ":= by decide +kernel"
    )
    pieces.append((offset, width, lemma))
    offset += width

for module, proofs in modules.items():
    lines = [
        "import RankChunks",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 60000",
        f"namespace {ns}",
        *proofs,
        f"end {ns}",
    ]
    (out / f"{module}.lean").write_text("\n".join(lines) + "\n")

final = [*(f"import {m}" for m in modules), f"namespace {ns}", "set_option maxRecDepth 4096"]
for n, k, lemma in reversed(pieces):
    following = "suffix_end" if n + k == 295 else f"suffix{n + k}"
    final.append(
        f"private theorem suffix{n} : searchSuffix {n} = false "
        f":= suffix_step {n} {k} {lemma} {following}"
    )
final += [
    "theorem search_false : search=false := suffix0",
    "#print axioms search_false",
    f"end {ns}",
]
(out / "RankDecision.lean").write_text("\n".join(final) + "\n")
(out / "rank-modules.txt").write_text("\n".join(modules) + "\n")
